import tkinter as tk
from tkinter import ttk, messagebox, filedialog
import urllib.request
import urllib.parse
import urllib.error
import html.parser
import threading
import re
import os
import json
from collections import deque

class HTMLTextRenderer(html.parser.HTMLParser):
    BLOCK_TAGS = {"p", "div", "br", "h1", "h2", "h3", "h4", "h5", "h6",
                  "li", "tr", "blockquote", "pre", "article", "section",
                  "header", "footer", "main", "nav", "aside", "ul", "ol"}
    SKIP_TAGS  = {"script", "style", "head", "noscript", "svg",
                  "iframe", "canvas"}
    HEADING_TAGS = {"h1", "h2", "h3", "h4", "h5", "h6"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.result      = []
        self.skip_depth  = 0
        self.in_pre      = False
        self._last_nl    = True
        self.links       = []
        self._cur_link   = None
        self._link_buf   = []

    def _push(self, text):
        if not text:
            return
        self.result.append(text)
        self._last_nl = text.endswith("\n")

    def _newline(self, n=1):
        needed = "\n" * n
        tail   = "".join(self.result[-2:])
        have   = len(tail) - len(tail.rstrip("\n"))
        extra  = max(0, n - have)
        if extra:
            self.result.append("\n" * extra)
            self._last_nl = True

    def handle_starttag(self, tag, attrs):
        if self.skip_depth or tag in self.SKIP_TAGS:
            if tag in self.SKIP_TAGS:
                self.skip_depth += 1
            return
        attrs_d = dict(attrs)
        if tag == "pre":
            self.in_pre = True
            self._newline(2)
        elif tag in self.HEADING_TAGS:
            level  = int(tag[1])
            prefix = "#" * level + " "
            self._newline(2)
            self._push(prefix)
        elif tag in self.BLOCK_TAGS:
            self._newline(1)
        elif tag == "a":
            self._cur_link = attrs_d.get("href", "")
            self._link_buf = []
        elif tag == "li":
            self._newline(1)
            self._push("  • ")
        elif tag == "hr":
            self._newline(1)
            self._push("─" * 60)
            self._newline(1)
        elif tag == "img":
            alt = attrs_d.get("alt", "")
            if alt:
                self._push(f"[Image: {alt}]")

    def handle_endtag(self, tag):
        if tag in self.SKIP_TAGS:
            if self.skip_depth:
                self.skip_depth -= 1
            return
        if self.skip_depth:
            return
        if tag == "pre":
            self.in_pre = False
            self._newline(2)
        elif tag in self.HEADING_TAGS:
            self._newline(2)
        elif tag in self.BLOCK_TAGS:
            self._newline(1)
        elif tag == "a" and self._cur_link is not None:
            text = "".join(self._link_buf).strip()
            href = self._cur_link
            if text:
                self.links.append((text, href))
                self._push(text)
            self._cur_link = None
            self._link_buf = []

    def handle_data(self, data):
        if self.skip_depth:
            return
        if self.in_pre:
            self._push(data)
            return
        text = re.sub(r"[\r\n\t ]+", " ", data)
        if not text.strip():
            return
        if self._cur_link is not None:
            self._link_buf.append(text)
        else:
            self._push(text)

    def get_text(self):
        raw = "".join(self.result)
        return re.sub(r"\n{3,}", "\n\n", raw).strip()

def fetch_url(url: str, timeout: int = 15) -> tuple[str, str, str]:
    if not re.match(r"^https?://", url, re.I):
        url = "https://" + url

    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) "
                "Chrome/91.0.4472.124 Safari/537.36"
            ),
            "Accept": "text/html,application/xhtml+xml,*/*;q=0.8",
            "Accept-Language": "en-US,en;q=0.5",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        final_url    = resp.url
        content_type = resp.headers.get_content_type()
        raw_bytes    = resp.read()

    charset = resp.headers.get_content_charset("utf-8") or "utf-8"
    try:
        body = raw_bytes.decode(charset, errors="replace")
    except LookupError:
        body = raw_bytes.decode("utf-8", errors="replace")

    return final_url, content_type, body

def is_search_query(text: str) -> bool:
    text = text.strip()
    if not text:
        return False
    if " " in text:
        return True
    if not re.search(r"\.[a-zA-Z]{2,}$", text) and not text.startswith("http"):
        return True
    return False

def make_search_url(query: str) -> str:
    return "https://html.duckduckgo.com/html/?q=" + urllib.parse.quote(query)

class BrowserTab(ttk.Frame):
    HISTORY_MAX = 50

    def __init__(self, parent, browser_app):
        super().__init__(parent)
        self.browser_app = browser_app
        
        self.history = deque(maxlen=self.HISTORY_MAX)
        self.future = deque(maxlen=self.HISTORY_MAX)
        self.current_url = ""
        self.loading = False
        self.page_links = []
        self.raw_html = ""
        self.viewing_source = False
        self.title_text = "New Tab"

        self._build_ui()

    def _build_ui(self):
        text_frame = ttk.Frame(self)
        text_frame.pack(side="left", fill="both", expand=True)

        self.text_widget = tk.Text(
            text_frame,
            wrap="word",
            bg="#ffffff", fg="#333333",
            insertbackground="#2196f3",
            selectbackground="#bbdefb",
            selectforeground="#000000",
            font=("Georgia", 12),
            padx=18, pady=14,
            relief="flat",
            state="disabled",
            cursor="arrow",
        )
        self.text_widget.pack(side="left", fill="both", expand=True)

        vsb = ttk.Scrollbar(text_frame, orient="vertical", command=self.text_widget.yview)
        vsb.pack(side="right", fill="y")
        self.text_widget.configure(yscrollcommand=vsb.set)

        self.text_widget.tag_configure("heading", font=("Georgia", 16, "bold"), foreground="#1976d2", spacing1=10, spacing3=5)
        self.text_widget.tag_configure("link", foreground="#1e88e5", underline=True)
        self.text_widget.tag_configure("bullet", foreground="#757575")
        self.text_widget.tag_configure("code", font=("Consolas", 11), background="#f5f5f5", foreground="#d81b60")
        self.text_widget.tag_configure("source", font=("Consolas", 10), foreground="#2e7d32")

        links_outer = ttk.Frame(self)
        links_outer.pack(side="right", fill="y", padx=(6, 0))

        lbl = tk.Label(links_outer, text="Page Links", bg="#e0e0e0", fg="#424242", font=("Helvetica", 10, "bold"), padx=6, pady=4)
        lbl.pack(fill="x")

        self.links_box = tk.Listbox(
            links_outer,
            bg="#f5f5f5", fg="#1e88e5",
            selectbackground="#1976d2",
            selectforeground="#ffffff",
            font=("Helvetica", 9),
            relief="flat",
            activestyle="none",
            width=30,
            exportselection=False,
        )
        self.links_box.pack(fill="both", expand=True)
        self.links_box.bind("<Double-Button-1>", self._on_link_click)
        self.links_box.bind("<Return>",          self._on_link_click)

        lsb = ttk.Scrollbar(links_outer, orient="vertical", command=self.links_box.yview)
        lsb.pack(side="right", fill="y")
        self.links_box.configure(yscrollcommand=lsb.set)

    def _on_link_click(self, event):
        sel = self.links_box.curselection()
        if not sel:
            return
        idx = sel[0]
        if idx >= len(self.page_links):
            return
        _, href = self.page_links[idx]
        if not href:
            return

        if href.startswith("//"):
            href = "https:" + href
        elif href.startswith("/"):
            parsed = urllib.parse.urlparse(self.current_url)
            href   = f"{parsed.scheme}://{parsed.netloc}{href}"
        elif not href.startswith("http"):
            base = self.current_url.rsplit("/", 1)[0]
            href = base + "/" + href

        self.browser_app.navigate(href)

    def toggle_source(self):
        if not self.raw_html:
            return
        
        self.viewing_source = not self.viewing_source
        self.text_widget.configure(state="normal")
        self.text_widget.delete("1.0", "end")
        
        if self.viewing_source:
            self.text_widget.insert("end", self.raw_html, "source")
        else:
            self.render_parsed_text()
            
        self.text_widget.configure(state="disabled")
        self.text_widget.yview_moveto(0)

    def render_parsed_text(self):
        renderer = HTMLTextRenderer()
        try:
            renderer.feed(self.raw_html)
        except Exception:
            pass

        text = renderer.get_text()
        self.page_links = renderer.links

        for line in text.splitlines(keepends=True):
            stripped = line.lstrip()
            if re.match(r"#+\s", stripped):
                self.text_widget.insert("end", line, "heading")
            elif stripped.startswith("• "):
                self.text_widget.insert("end", line, "bullet")
            else:
                self.text_widget.insert("end", line)

        self.links_box.delete(0, "end")
        seen = set()
        for txt, href in self.page_links:
            display = txt[:40] + ("…" if len(txt) > 40 else "")
            if display not in seen:
                seen.add(display)
                self.links_box.insert("end", display)

class PurePyBrowser(tk.Tk):
    BOOKMARKS_FILE = "bookmarks.json"

    def __init__(self):
        super().__init__()
        self.title("PurePy Browser")
        self.geometry("1200x800")
        self.minsize(800, 600)
        
        self.tabs = []
        self.bookmarks = self._load_bookmarks()

        self._configure_style()
        self._build_ui()
        self._bind_keys()
        
        self.new_tab()
        self.show_start_page(self.current_tab())

    def _configure_style(self):
        self.configure(bg="#f0f0f0")
        style = ttk.Style(self)
        style.theme_use("clam")

        BG = "#f0f0f0"
        BAR = "#e0e0e0"
        ACC = "#1976d2"
        FG = "#333333"

        style.configure("TFrame", background=BG)
        style.configure("Bar.TFrame", background=BAR)
        style.configure("TLabel", background=BG, foreground=FG)
        style.configure("TButton", background="#fafafa", foreground=FG, relief="flat", padding=(6, 4))
        style.map("TButton", background=[("active", "#eeeeee")])
        
        style.configure("Accent.TButton", background=ACC, foreground="#ffffff", padding=(10, 4))
        style.map("Accent.TButton", background=[("active", "#1565c0")])
        
        style.configure("TProgressbar", troughcolor=BAR, background=ACC, thickness=4)
        style.configure("TNotebook", background=BAR, borderwidth=0)
        style.configure("TNotebook.Tab", padding=(12, 6), font=("Segoe UI", 10))
        style.map("TNotebook.Tab", background=[("selected", "#ffffff")], expand=[("selected", [0, 0, 0, 0])])

    def _build_ui(self):
        toolbar = ttk.Frame(self, style="Bar.TFrame")
        toolbar.pack(fill="x", padx=0, pady=0)

        nav_frame = ttk.Frame(toolbar, style="Bar.TFrame")
        nav_frame.pack(side="left", padx=6, pady=6)

        self.btn_back    = ttk.Button(nav_frame, text="◁", width=3, command=self.go_back)
        self.btn_forward = ttk.Button(nav_frame, text="▷", width=3, command=self.go_forward)
        self.btn_reload  = ttk.Button(nav_frame, text="↻", width=3, command=self.reload)
        self.btn_home    = ttk.Button(nav_frame, text="⌂", width=3, command=self.go_home)

        for btn in (self.btn_back, self.btn_forward, self.btn_reload, self.btn_home):
            btn.pack(side="left", padx=2)

        addr_frame = ttk.Frame(toolbar, style="Bar.TFrame")
        addr_frame.pack(side="left", fill="x", expand=True, padx=6, pady=6)

        self.url_var = tk.StringVar()
        self.url_entry = ttk.Entry(addr_frame, textvariable=self.url_var, font=("Segoe UI", 11))
        self.url_entry.pack(side="left", fill="x", expand=True, ipady=4)
        self.url_entry.bind("<Return>", lambda e: self.on_navigate_input())

        self.btn_go = ttk.Button(addr_frame, text="Go / Search", style="Accent.TButton", command=self.on_navigate_input)
        self.btn_go.pack(side="left", padx=(4, 0))

        actions_frame = ttk.Frame(toolbar, style="Bar.TFrame")
        actions_frame.pack(side="right", padx=6, pady=6)

        self.btn_bookmark = ttk.Button(actions_frame, text="★", width=3, command=self.toggle_bookmark)
        self.btn_bookmark.pack(side="left", padx=2)
        
        self.btn_source = ttk.Button(actions_frame, text="</>", width=3, command=self.toggle_source)
        self.btn_source.pack(side="left", padx=2)

        self.btn_save = ttk.Button(actions_frame, text="💾", width=3, command=self.save_page)
        self.btn_save.pack(side="left", padx=2)

        self.bookmarks_frame = ttk.Frame(self, style="Bar.TFrame")
        self.bookmarks_frame.pack(fill="x", padx=4, pady=2)
        self._render_bookmarks_bar()

        self.progress = ttk.Progressbar(self, mode="indeterminate", style="TProgressbar")

        self.notebook_frame = ttk.Frame(self)
        self.notebook_frame.pack(fill="both", expand=True)
        
        self.notebook = ttk.Notebook(self.notebook_frame)
        self.notebook.pack(side="left", fill="both", expand=True, padx=4, pady=(4, 0))
        self.notebook.bind("<<NotebookTabChanged>>", self._on_tab_changed)
        
        new_tab_btn = ttk.Button(self.notebook_frame, text="+", width=2, command=self.new_tab)
        new_tab_btn.pack(side="left", anchor="n", pady=(4, 0), padx=2)

        status_frame = tk.Frame(self, bg="#e0e0e0", height=24)
        status_frame.pack(fill="x", padx=0, pady=0)
        status_frame.pack_propagate(False)

        self.status_var = tk.StringVar(value="Ready")
        tk.Label(status_frame, textvariable=self.status_var, bg="#e0e0e0", fg="#616161", font=("Segoe UI", 9), anchor="w", padx=8).pack(fill="x", expand=True)

    def _bind_keys(self):
        self.bind("<Alt-Left>",  lambda e: self.go_back())
        self.bind("<Alt-Right>", lambda e: self.go_forward())
        self.bind("<F5>",        lambda e: self.reload())
        self.bind("<Control-t>", lambda e: self.new_tab())
        self.bind("<Control-w>", lambda e: self.close_current_tab())
        self.bind("<Control-l>", lambda e: (self.url_entry.focus_set(), self.url_entry.select_range(0, "end")))
        self.bind("<Control-s>", lambda e: self.save_page())
        self.bind("<Control-u>", lambda e: self.toggle_source())

    def _load_bookmarks(self):
        if os.path.exists(self.BOOKMARKS_FILE):
            try:
                with open(self.BOOKMARKS_FILE, "r", encoding="utf-8") as f:
                    return json.load(f)
            except Exception:
                return []
        return [
            {"title": "DuckDuckGo", "url": "https://html.duckduckgo.com/html/"},
            {"title": "Wikipedia", "url": "https://en.wikipedia.org/"},
            {"title": "Python Docs", "url": "https://docs.python.org/3/"}
        ]

    def _save_bookmarks(self):
        try:
            with open(self.BOOKMARKS_FILE, "w", encoding="utf-8") as f:
                json.dump(self.bookmarks, f, indent=4)
        except Exception as e:
            pass

    def _render_bookmarks_bar(self):
        for widget in self.bookmarks_frame.winfo_children():
            widget.destroy()
        
        for bk in self.bookmarks[:10]:
            btn = ttk.Button(self.bookmarks_frame, text=bk["title"][:15], command=lambda url=bk["url"]: self.navigate(url))
            btn.pack(side="left", padx=2)

    def toggle_bookmark(self):
        tab = self.current_tab()
        if not tab or not tab.current_url or not tab.current_url.startswith("http"):
            return
            
        url = tab.current_url
        title = tab.title_text

        for i, bk in enumerate(self.bookmarks):
            if bk["url"] == url:
                self.bookmarks.pop(i)
                self._save_bookmarks()
                self._render_bookmarks_bar()
                self._set_status("Bookmark removed.")
                self.btn_bookmark.configure(text="☆")
                return
                
        self.bookmarks.append({"title": title, "url": url})
        self._save_bookmarks()
        self._render_bookmarks_bar()
        self._set_status("Page bookmarked.")
        self.btn_bookmark.configure(text="★")

    def _update_bookmark_icon(self, url):
        for bk in self.bookmarks:
            if bk["url"] == url:
                self.btn_bookmark.configure(text="★")
                return
        self.btn_bookmark.configure(text="☆")

    def current_tab(self):
        if not self.tabs:
            return None
        try:
            selected_id = self.notebook.select()
            for tab in self.tabs:
                if str(tab) == selected_id:
                    return tab
        except tk.TclError:
            pass
        return None

    def new_tab(self):
        tab = BrowserTab(self.notebook, self)
        self.tabs.append(tab)
        self.notebook.add(tab, text="New Tab")
        self.notebook.select(tab)
        self.show_start_page(tab)

    def close_current_tab(self):
        if len(self.tabs) <= 1:
            return
        tab = self.current_tab()
        if tab:
            self.notebook.forget(tab)
            self.tabs.remove(tab)
            tab.destroy()

    def _on_tab_changed(self, event):
        tab = self.current_tab()
        if tab:
            self.url_var.set(tab.current_url)
            self.title(f"PurePy Browser — {tab.title_text}")
            self._update_bookmark_icon(tab.current_url)
            if tab.loading:
                self.progress.pack(fill="x", before=self.notebook_frame)
                self.progress.start(12)
            else:
                self.progress.stop()
                self.progress.pack_forget()

    def go_home(self):
        tab = self.current_tab()
        if tab:
            self.show_start_page(tab)

    def go_back(self):
        tab = self.current_tab()
        if tab and len(tab.history) >= 2:
            tab.future.appendleft(tab.history.pop())
            url = tab.history[-1]
            self._navigate_internal(url, record=False)

    def go_forward(self):
        tab = self.current_tab()
        if tab and tab.future:
            url = tab.future.popleft()
            self._navigate_internal(url, record=False)

    def reload(self):
        tab = self.current_tab()
        if tab and tab.current_url and tab.current_url.startswith("http"):
            self._navigate_internal(tab.current_url, record=False)

    def show_start_page(self, tab):
        tab.current_url = "browser://start"
        tab.title_text = "Start Page"
        self.url_var.set("")
        self._update_tab_title(tab)
        
        tab.raw_html = ""
        tab.page_links = []
        tab.viewing_source = False
        
        tab.text_widget.configure(state="normal")
        tab.text_widget.delete("1.0", "end")
        
        tab.text_widget.insert("end", "\n\nWelcome to PurePy Browser!\n\n", "heading")
        tab.text_widget.insert("end", "A lightweight, no-dependency Python browser.\n\n")
        tab.text_widget.insert("end", "To get started, enter a URL or search query in the address bar above.\n\n")
        tab.text_widget.insert("end", "Features:\n")
        tab.text_widget.insert("end", "  • Tabbed browsing\n", "bullet")
        tab.text_widget.insert("end", "  • Integrated DuckDuckGo search\n", "bullet")
        tab.text_widget.insert("end", "  • Bookmarks\n", "bullet")
        tab.text_widget.insert("end", "  • View Source and Save Page\n", "bullet")
        
        tab.text_widget.configure(state="disabled")
        tab.links_box.delete(0, "end")
        self._set_status("Ready")

    def on_navigate_input(self):
        raw = self.url_var.get().strip()
        if not raw:
            return
        
        if is_search_query(raw):
            self.navigate(make_search_url(raw))
        else:
            self.navigate(raw)

    def navigate(self, url: str):
        self._navigate_internal(url, record=True)

    def _navigate_internal(self, url: str, record: bool = True):
        tab = self.current_tab()
        if not tab:
            return

        if not url.strip() or url.startswith("browser://"):
            return

        if not re.match(r"^https?://", url, re.I):
            url = "https://" + url

        if tab.loading:
            return

        tab.loading = True
        self._set_status(f"Connecting to {url} …")
        self.url_var.set(url)
        self.progress.pack(fill="x", before=self.notebook_frame)
        self.progress.start(12)

        thread = threading.Thread(target=self._fetch_thread, args=(tab, url, record), daemon=True)
        thread.start()

    def _fetch_thread(self, tab, url: str, record: bool):
        try:
            final_url, ctype, body = fetch_url(url)
            self.after(0, self._render_page, tab, final_url, ctype, body, record)
        except urllib.error.HTTPError as e:
            self.after(0, self._show_error, tab, url, f"HTTP {e.code}: {e.reason}\n{url}")
        except urllib.error.URLError as e:
            self.after(0, self._show_error, tab, url, f"Cannot reach server:\n{e.reason}\n\n{url}")
        except Exception as e:
            self.after(0, self._show_error, tab, url, f"Error: {e}")

    def _render_page(self, tab, url: str, ctype: str, body: str, record: bool):
        tab.loading = False
        if tab == self.current_tab():
            self.progress.stop()
            self.progress.pack_forget()

        tab.current_url = url
        tab.raw_html = body
        tab.viewing_source = False

        if record:
            if not tab.history or tab.history[-1] != url:
                tab.history.append(url)
            tab.future.clear()

        parsed = urllib.parse.urlparse(url)
        domain = parsed.netloc.replace("www.", "")
        path_end = parsed.path.strip("/").split("/")[-1] if parsed.path else ""
        
        title_match = re.search(r'<title[^>]*>(.*?)</title>', body, re.IGNORECASE | re.DOTALL)
        if title_match:
            tab.title_text = title_match.group(1).strip()
        else:
            tab.title_text = f"{domain}/{path_end}" if path_end else domain
            if not tab.title_text:
                tab.title_text = url

        self._update_tab_title(tab)
        
        if tab == self.current_tab():
            self.url_var.set(url)
            self.title(f"PurePy Browser — {tab.title_text}")
            self._update_bookmark_icon(url)

        tab.text_widget.configure(state="normal")
        tab.text_widget.delete("1.0", "end")
        
        tab.render_parsed_text()
        
        tab.text_widget.configure(state="disabled")
        tab.text_widget.yview_moveto(0)

        if tab == self.current_tab():
            self._set_status(f"✓ {url} — {len(tab.text_widget.get('1.0', 'end')):,} chars")

    def _update_tab_title(self, tab):
        try:
            idx = self.notebook.index(tab)
            display_title = tab.title_text[:20] + ("…" if len(tab.title_text) > 20 else "")
            self.notebook.tab(idx, text=display_title)
        except tk.TclError:
            pass

    def _show_error(self, tab, url: str, msg: str):
        tab.loading = False
        if tab == self.current_tab():
            self.progress.stop()
            self.progress.pack_forget()

        tab.current_url = url
        tab.title_text = "Error"
        self._update_tab_title(tab)

        tab.text_widget.configure(state="normal")
        tab.text_widget.delete("1.0", "end")
        tab.text_widget.insert("end", f"\n\n⚠ Could not load page\n\n{msg}\n", "heading")
        tab.text_widget.configure(state="disabled")
        
        if tab == self.current_tab():
            self._set_status("Error loading page")

    def save_page(self):
        tab = self.current_tab()
        if not tab or not tab.raw_html:
            messagebox.showinfo("Info", "No page content to save.")
            return

        parsed = urllib.parse.urlparse(tab.current_url)
        default_name = parsed.netloc + parsed.path.replace("/", "_")
        if not default_name.endswith(".html"):
            default_name += ".html"
            
        file_path = filedialog.asksaveasfilename(
            defaultextension=".html",
            initialfile=default_name,
            title="Save Page As",
            filetypes=[("HTML files", "*.html"), ("All files", "*.*")]
        )
        
        if file_path:
            try:
                with open(file_path, "w", encoding="utf-8") as f:
                    f.write(tab.raw_html)
                self._set_status(f"Saved to {file_path}")
            except Exception as e:
                messagebox.showerror("Error", f"Failed to save file:\n{e}")

    def toggle_source(self):
        tab = self.current_tab()
        if tab:
            tab.toggle_source()
            if tab.viewing_source:
                self.btn_source.configure(style="Accent.TButton")
                self._set_status("Viewing HTML Source")
            else:
                self.btn_source.configure(style="TButton")
                self._set_status("Viewing Rendered Text")

    def _set_status(self, msg: str):
        self.status_var.set(msg)
        self.update_idletasks()

if __name__ == "__main__":
    app = PurePyBrowser()
    app.mainloop()
