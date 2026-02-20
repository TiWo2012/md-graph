#!/usr/bin/env python3

"""Simple Obsidian-like markdown graph viewer.

- Scans a folder for .md files
- Builds links from wiki-links [[Note]] and markdown links [text](path.md)
- Displays a dark-theme force-directed graph where nodes are circles
"""

from __future__ import annotations

import argparse
import math
import random
import re
import shutil
import stat
from dataclasses import dataclass, field
from pathlib import Path
import sys
import tkinter as tk
from typing import Dict, List, Set, Tuple


WIKILINK_RE = re.compile(r"\[\[([^\]|#]+)")
MDLINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")


@dataclass
class Node:
    key: str
    label: str
    pos: List[float]
    vel: List[float] = field(default_factory=lambda: [0.0, 0.0])
    links: Set[str] = field(default_factory=set)
    source_path: Path | None = None


class MarkdownGraphApp:
    def __init__(self, root: tk.Tk, graph: Dict[str, Node], folder: Path) -> None:
        self.root = root
        self.folder = folder
        self.graph = graph
        self.nodes = list(graph.values())
        self.node_index = {n.key: i for i, n in enumerate(self.nodes)}

        self.width = 1200
        self.height = 760
        self.bg = "#0f1116"
        self.node_color = "#5e81ac"
        self.node_stroke = "#88c0d0"
        self.edge_color = "#384152"
        self.text_color = "#d8dee9"

        root.title("Markdown Graph")
        root.configure(bg=self.bg)

        self.main_frame = tk.Frame(root, bg=self.bg)
        self.main_frame.pack(fill=tk.BOTH, expand=True)

        self.canvas = tk.Canvas(self.main_frame, width=self.width, height=self.height, bg=self.bg, highlightthickness=0)
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        self.preview_bg = "#151922"
        self.preview_header_fg = "#e5e9f0"
        self.preview_text_fg = "#d8dee9"
        self.preview_box_width = 360
        self.preview_rect_item: int | None = None
        self.preview_title_item: int | None = None
        self.preview_body_item: int | None = None
        self.preview_close_item: int | None = None
        self.preview_close_bounds: tuple[float, float, float, float] | None = None
        self.preview_visible = False
        self.preview_node_key: str | None = None
        self.preview_content = ""

        self.status_var = tk.StringVar(value="Ready")
        self.status_label = tk.Label(
            root,
            textvariable=self.status_var,
            bg=self.bg,
            fg="#9aa4b2",
            anchor="e",
            justify=tk.RIGHT,
            padx=10,
            pady=6,
            font=("Helvetica", 9),
        )
        self.status_label.pack(side=tk.BOTTOM, fill=tk.X)

        self.radius = 14
        self.centering_strength = 0.002
        self.repulsion_strength = 7000.0
        self.spring_strength = 0.012
        self.spring_length = 120.0
        self.drag = 0.86
        self.damping_strength = 0.08
        self.max_speed = 8.0
        self.dt = 1.0
        self.sim_steps_per_frame = 8
        self.rescan_interval_ms = 5000
        self.max_force = 250.0

        self.node_items: Dict[str, int] = {}
        self.text_items: Dict[str, int] = {}
        self.edge_items: Dict[Tuple[str, str], int] = {}

        self.selected_node: str | None = None
        self.press_node: str | None = None
        self.press_screen_pos: tuple[float, float] = (0.0, 0.0)
        self.drag_started = False
        self.drag_threshold_px = 4.0

        # View transform: world-space graph viewed through screen-space camera.
        self.zoom = 1.0
        self.min_zoom = 0.25
        self.max_zoom = 3.5
        self.pan_x = self.width / 2
        self.pan_y = self.height / 2
        self.panning = False
        self.pan_start = (0.0, 0.0)
        self.pan_origin = (self.pan_x, self.pan_y)

        self._init_positions()
        self._build_scene()

        self.canvas.bind("<ButtonPress-1>", self._on_press)
        self.canvas.bind("<ButtonRelease-1>", self._on_release)
        self.canvas.bind("<Double-Button-1>", self._on_double_click)
        self.canvas.bind("<B1-Motion>", self._on_drag)
        self.canvas.bind("<ButtonPress-3>", self._on_pan_start)
        self.canvas.bind("<ButtonRelease-3>", self._on_pan_end)
        self.canvas.bind("<B3-Motion>", self._on_pan_drag)
        self.canvas.bind("<ButtonPress-2>", self._on_pan_start)
        self.canvas.bind("<ButtonRelease-2>", self._on_pan_end)
        self.canvas.bind("<B2-Motion>", self._on_pan_drag)
        self.canvas.bind("<MouseWheel>", self._on_mousewheel)
        self.canvas.bind("<Button-4>", self._on_mousewheel)
        self.canvas.bind("<Button-5>", self._on_mousewheel)
        self.canvas.bind("<Configure>", self._on_resize)

        self.root.after(self.rescan_interval_ms, self._rescan_graph)
        self._tick()

    def _world_to_screen(self, x: float, y: float) -> tuple[float, float]:
        return x * self.zoom + self.pan_x, y * self.zoom + self.pan_y

    def _screen_to_world(self, x: float, y: float) -> tuple[float, float]:
        return (x - self.pan_x) / self.zoom, (y - self.pan_y) / self.zoom

    def _zoom_at(self, sx: float, sy: float, factor: float) -> None:
        before_x, before_y = self._screen_to_world(sx, sy)
        self.zoom = max(self.min_zoom, min(self.max_zoom, self.zoom * factor))
        # Keep the cursor pinned to the same world point while zooming.
        self.pan_x = sx - before_x * self.zoom
        self.pan_y = sy - before_y * self.zoom

    def _init_positions(self) -> None:
        for n in self.nodes:
            n.pos[0] = random.uniform(-200, 200)
            n.pos[1] = random.uniform(-150, 150)

    def _build_scene(self) -> None:
        for src in self.nodes:
            for dst in src.links:
                if dst not in self.graph:
                    continue
                a, b = sorted((src.key, dst))
                if (a, b) not in self.edge_items:
                    line = self.canvas.create_line(0, 0, 0, 0, fill=self.edge_color, width=1)
                    self.edge_items[(a, b)] = line

        for n in self.nodes:
            circle = self.canvas.create_oval(0, 0, 0, 0, fill=self.node_color, outline=self.node_stroke, width=1)
            text = self.canvas.create_text(0, 0, text=n.label, fill=self.text_color, font=("Helvetica", 10))
            self.node_items[n.key] = circle
            self.text_items[n.key] = text

        self._redraw()

    def _on_resize(self, event: tk.Event) -> None:
        self.width = max(100, int(event.width))
        self.height = max(100, int(event.height))

    def _on_mousewheel(self, event: tk.Event) -> None:
        if getattr(event, "num", None) == 4:
            factor = 1.1
        elif getattr(event, "num", None) == 5:
            factor = 1 / 1.1
        else:
            delta = getattr(event, "delta", 0)
            if delta == 0:
                return
            factor = 1.1 if delta > 0 else 1 / 1.1
        self._zoom_at(event.x, event.y, factor)

    def _on_press(self, event: tk.Event) -> None:
        if self._handle_preview_close_click(event.x, event.y):
            self.selected_node = None
            self.press_node = None
            self.drag_started = False
            return

        nearest = self._find_node_at_screen(event.x, event.y)
        self.selected_node = nearest
        self.press_node = nearest
        self.press_screen_pos = (event.x, event.y)
        self.drag_started = False
        if nearest is None:
            self.status_var.set(f"Click: no node at ({event.x}, {event.y})")
        else:
            self.status_var.set(f"Click: {nearest}")

    def _on_release(self, event: tk.Event) -> None:
        self.selected_node = None
        self.press_node = None

    def _on_double_click(self, event: tk.Event) -> None:
        if self._handle_preview_close_click(event.x, event.y):
            return
        key = self._find_node_at_screen(event.x, event.y)
        if key is not None:
            self._toggle_preview(key)
            self.status_var.set(f"Double-click: {key}")
        else:
            self.status_var.set(f"Double-click: no node at ({event.x}, {event.y})")

    def _handle_preview_close_click(self, sx: float, sy: float) -> bool:
        if not self.preview_visible or self.preview_close_bounds is None:
            return False
        x1, y1, x2, y2 = self.preview_close_bounds
        if x1 <= sx <= x2 and y1 <= sy <= y2:
            key = self.preview_node_key or "preview"
            self.preview_visible = False
            self.preview_node_key = None
            self.preview_content = ""
            self.status_var.set(f"Preview closed via X: {key}")
            return True
        return False

    def _on_drag(self, event: tk.Event) -> None:
        if self.selected_node is None:
            return
        dx = event.x - self.press_screen_pos[0]
        dy = event.y - self.press_screen_pos[1]
        if not self.drag_started and dx * dx + dy * dy < self.drag_threshold_px * self.drag_threshold_px:
            return
        self.drag_started = True
        wx, wy = self._screen_to_world(event.x, event.y)
        node = self.graph[self.selected_node]
        node.pos[0] = wx
        node.pos[1] = wy
        node.vel[0] = 0.0
        node.vel[1] = 0.0

    def _find_node_at_screen(self, sx: float, sy: float) -> str | None:
        nearest = None
        screen_r = max(6.0, self.radius * self.zoom)
        nearest_d2 = (screen_r * 2.5) ** 2
        for n in self.nodes:
            nx, ny = self._world_to_screen(n.pos[0], n.pos[1])
            dx = nx - sx
            dy = ny - sy
            d2 = dx * dx + dy * dy
            if d2 < nearest_d2:
                nearest_d2 = d2
                nearest = n.key
        return nearest

    def _toggle_preview(self, key: str) -> None:
        if self.preview_visible and self.preview_node_key == key:
            self.preview_visible = False
            self.preview_node_key = None
            self.preview_content = ""
            self.status_var.set(f"Preview hidden: {key}")
            return

        node = self.graph[key]
        self.preview_content = self._load_note_preview(node)
        self.preview_visible = True
        self.preview_node_key = key
        self.status_var.set(f"Preview shown: {key}")

    def _load_note_preview(self, node: Node) -> str:
        path = node.source_path
        if path is None or not path.exists():
            link_count = len(node.links)
            return f"No source file found for this node.\n\nOutgoing links: {link_count}"
        try:
            raw = path.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            return f"Failed to read: {path.name}"

        text = raw.strip()
        if not text:
            return f"{path.name}\n\n(Empty file)"
        max_chars = 3000
        if len(text) > max_chars:
            return text[:max_chars].rstrip() + "\n\n..."
        return text

    def _on_pan_start(self, event: tk.Event) -> None:
        self.panning = True
        self.pan_start = (event.x, event.y)
        self.pan_origin = (self.pan_x, self.pan_y)

    def _on_pan_end(self, _event: tk.Event) -> None:
        self.panning = False

    def _on_pan_drag(self, event: tk.Event) -> None:
        if not self.panning:
            return
        dx = event.x - self.pan_start[0]
        dy = event.y - self.pan_start[1]
        self.pan_x = self.pan_origin[0] + dx
        self.pan_y = self.pan_origin[1] + dy

    def _tick(self) -> None:
        step_dt = self.dt / max(1, self.sim_steps_per_frame)
        for _ in range(self.sim_steps_per_frame):
            self._simulate(step_dt)
        self._redraw()
        self.root.after(16, self._tick)

    def _rescan_graph(self) -> None:
        self.root.after(self.rescan_interval_ms, self._rescan_graph)
        new_graph = load_graph(self.folder)

        for key, new_node in new_graph.items():
            old_node = self.graph.get(key)
            if old_node is not None:
                new_node.pos = old_node.pos.copy()
                new_node.vel = old_node.vel.copy()
            else:
                new_node.pos = [random.uniform(-200, 200), random.uniform(-150, 150)]
                new_node.vel = [0.0, 0.0]

        self.graph = new_graph
        self.nodes = list(new_graph.values())
        self.node_index = {n.key: i for i, n in enumerate(self.nodes)}
        if self.selected_node not in self.graph:
            self.selected_node = None
        if self.preview_node_key not in self.graph:
            self.preview_visible = False
            self.preview_node_key = None
            self.preview_content = ""
        elif self.preview_visible and self.preview_node_key is not None:
            self.preview_content = self._load_note_preview(self.graph[self.preview_node_key])

        self.canvas.delete("all")
        self.node_items.clear()
        self.text_items.clear()
        self.edge_items.clear()
        # Canvas item IDs are invalid after delete("all"), so force recreation.
        self.preview_rect_item = None
        self.preview_title_item = None
        self.preview_body_item = None
        self.preview_close_item = None
        self.preview_close_bounds = None
        self._build_scene()

    def _simulate(self, step_dt: float) -> None:
        n = len(self.nodes)
        if n <= 1:
            return

        forces = [[0.0, 0.0] for _ in range(n)]

        for i in range(n):
            ni = self.nodes[i]
            for j in range(i + 1, n):
                nj = self.nodes[j]
                dx = nj.pos[0] - ni.pos[0]
                dy = nj.pos[1] - ni.pos[1]
                dist2 = dx * dx + dy * dy + 0.01
                dist = math.sqrt(dist2)

                rep = self.repulsion_strength / dist2
                rx = (dx / dist) * rep
                ry = (dy / dist) * rep

                forces[i][0] -= rx
                forces[i][1] -= ry
                forces[j][0] += rx
                forces[j][1] += ry

        for src in self.nodes:
            i = self.node_index[src.key]
            for dst_key in src.links:
                j = self.node_index.get(dst_key)
                if j is None or j <= i:
                    continue
                dst = self.nodes[j]
                dx = dst.pos[0] - src.pos[0]
                dy = dst.pos[1] - src.pos[1]
                dist = math.sqrt(dx * dx + dy * dy) + 0.001
                stretch = dist - self.spring_length
                fx = self.spring_strength * stretch * (dx / dist)
                fy = self.spring_strength * stretch * (dy / dist)

                forces[i][0] += fx
                forces[i][1] += fy
                forces[j][0] -= fx
                forces[j][1] -= fy

        for i, node in enumerate(self.nodes):
            if node.key == self.selected_node:
                continue

            forces[i][0] += (-node.pos[0]) * self.centering_strength
            forces[i][1] += (-node.pos[1]) * self.centering_strength
            # Explicit velocity damping force for additional stabilization.
            forces[i][0] += -node.vel[0] * self.damping_strength
            forces[i][1] += -node.vel[1] * self.damping_strength
            force_mag = math.hypot(forces[i][0], forces[i][1])
            if force_mag > self.max_force:
                scale = self.max_force / force_mag
                forces[i][0] *= scale
                forces[i][1] *= scale

            substep_drag = self.drag ** step_dt
            node.vel[0] = (node.vel[0] + forces[i][0] * step_dt) * substep_drag
            node.vel[1] = (node.vel[1] + forces[i][1] * step_dt) * substep_drag

            speed = math.hypot(node.vel[0], node.vel[1])
            if speed > self.max_speed:
                node.vel[0] = node.vel[0] / speed * self.max_speed
                node.vel[1] = node.vel[1] / speed * self.max_speed

            node.pos[0] += node.vel[0]
            node.pos[1] += node.vel[1]

    def _redraw(self) -> None:
        edge_width = max(1.0, min(2.2, self.zoom))
        node_r = max(6.0, self.radius * self.zoom)

        for (a, b), line_id in self.edge_items.items():
            na = self.graph[a]
            nb = self.graph[b]
            ax, ay = self._world_to_screen(na.pos[0], na.pos[1])
            bx, by = self._world_to_screen(nb.pos[0], nb.pos[1])
            self.canvas.coords(line_id, ax, ay, bx, by)
            self.canvas.itemconfig(line_id, width=edge_width)

        for node in self.nodes:
            x, y = self._world_to_screen(node.pos[0], node.pos[1])
            r = node_r
            self.canvas.coords(self.node_items[node.key], x - r, y - r, x + r, y + r)
            self.canvas.coords(self.text_items[node.key], x, y + r + 12)

        self._draw_preview_overlay()

    def _draw_preview_overlay(self) -> None:
        margin = 12
        left = self.width - self.preview_box_width - margin
        right = self.width - margin
        top = margin
        bottom = self.height - margin

        if not self.preview_visible or self.preview_node_key is None:
            if self.preview_rect_item is not None:
                self.canvas.itemconfig(self.preview_rect_item, state=tk.HIDDEN)
            if self.preview_title_item is not None:
                self.canvas.itemconfig(self.preview_title_item, state=tk.HIDDEN)
            if self.preview_body_item is not None:
                self.canvas.itemconfig(self.preview_body_item, state=tk.HIDDEN)
            if self.preview_close_item is not None:
                self.canvas.itemconfig(self.preview_close_item, state=tk.HIDDEN)
            self.preview_close_bounds = None
            return

        if self.preview_rect_item is None:
            self.preview_rect_item = self.canvas.create_rectangle(
                left, top, right, bottom, fill=self.preview_bg, outline="#2b3444", width=1
            )
        else:
            self.canvas.coords(self.preview_rect_item, left, top, right, bottom)
            self.canvas.itemconfig(self.preview_rect_item, state=tk.NORMAL)

        title = self.graph[self.preview_node_key].label
        if self.preview_title_item is None:
            self.preview_title_item = self.canvas.create_text(
                left + 12,
                top + 12,
                anchor="nw",
                text=title,
                fill=self.preview_header_fg,
                font=("Helvetica", 12, "bold"),
            )
        else:
            self.canvas.coords(self.preview_title_item, left + 12, top + 12)
            self.canvas.itemconfig(self.preview_title_item, text=title, state=tk.NORMAL)

        body_text = self.preview_content
        if self.preview_body_item is None:
            self.preview_body_item = self.canvas.create_text(
                left + 12,
                top + 40,
                anchor="nw",
                text=body_text,
                fill=self.preview_text_fg,
                font=("Helvetica", 10),
                width=max(120, self.preview_box_width - 24),
            )
        else:
            self.canvas.coords(self.preview_body_item, left + 12, top + 40)
            self.canvas.itemconfig(
                self.preview_body_item,
                text=body_text,
                width=max(120, self.preview_box_width - 24),
                state=tk.NORMAL,
            )

        close_x = right - 16
        close_y = top + 14
        if self.preview_close_item is None:
            self.preview_close_item = self.canvas.create_text(
                close_x,
                close_y,
                anchor="center",
                text="X",
                fill="#c8d0dc",
                font=("Helvetica", 11, "bold"),
            )
        else:
            self.canvas.coords(self.preview_close_item, close_x, close_y)
            self.canvas.itemconfig(self.preview_close_item, text="X", state=tk.NORMAL)
        self.preview_close_bounds = (close_x - 12, close_y - 12, close_x + 12, close_y + 12)

        self.canvas.tag_raise(self.preview_rect_item)
        self.canvas.tag_raise(self.preview_title_item)
        self.canvas.tag_raise(self.preview_body_item)
        self.canvas.tag_raise(self.preview_close_item)


def normalize_note_name(raw: str) -> str:
    name = raw.strip().replace("\\", "/")
    if name.endswith(".md"):
        name = name[:-3]
    if name.endswith(".org"):
        name = name[:-4]
    if "/" in name:
        name = name.split("/")[-1]
    return name.strip()


def parse_links(content: str) -> Set[str]:
    links: Set[str] = set()
    for m in WIKILINK_RE.finditer(content):
        links.add(normalize_note_name(m.group(1)))
    for m in MDLINK_RE.finditer(content):
        target = m.group(1)
        if target.startswith("http://") or target.startswith("https://"):
            continue
        if ".md" in target or ".org" in target:
            links.add(normalize_note_name(target.split("#")[0]))
    return {x for x in links if x}


def load_graph(folder: Path) -> Dict[str, Node]:
    allowed_suffixes = {".md", ".org"}
    files = sorted(p for p in folder.rglob("*") if p.is_file() and p.suffix.lower() in allowed_suffixes)
    graph: Dict[str, Node] = {}

    for p in files:
        key = normalize_note_name(p.stem)
        graph[key] = Node(key=key, label=key, pos=[0.0, 0.0], source_path=p)

    for p in files:
        key = normalize_note_name(p.stem)
        try:
            text = p.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        out_links = parse_links(text)
        graph[key].links.update(k for k in out_links if k in graph and k != key)

    if not graph:
        demo = ["Home", "Ideas", "Project", "Journal", "Books", "Tasks"]
        for d in demo:
            graph[d] = Node(key=d, label=d, pos=[0.0, 0.0])
        edges = [("Home", "Ideas"), ("Home", "Project"), ("Project", "Tasks"), ("Ideas", "Books"), ("Journal", "Home")]
        for a, b in edges:
            graph[a].links.add(b)
            graph[b].links.add(a)

    return graph


def install_linux_binary(source_file: Path) -> int:
    if not sys.platform.startswith("linux"):
        print("Install is only supported on Linux.")
        return 1

    target_dir = Path.home() / ".local" / "bin"
    target_dir.mkdir(parents=True, exist_ok=True)
    target = target_dir / "markdown-graph"
    shutil.copy2(source_file, target)

    current_mode = target.stat().st_mode
    target.chmod(current_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)

    print(f"Installed to: {target}")
    print("Run with: markdown-graph [folder]")
    print("If command is not found, add ~/.local/bin to your PATH.")
    return 0


def main() -> None:
    parser = argparse.ArgumentParser(description="Simple markdown graph viewer")
    parser.add_argument("--install", action="store_true", help="Install this script to ~/.local/bin/markdown-graph (Linux only)")
    parser.add_argument("folder", nargs="?", default=".", help="Folder containing markdown notes")
    args = parser.parse_args()

    if args.install:
        raise SystemExit(install_linux_binary(Path(__file__).resolve()))

    folder = Path(args.folder).resolve()
    graph = load_graph(folder)

    root = tk.Tk()
    app = MarkdownGraphApp(root, graph, folder)
    root.minsize(700, 420)
    root.mainloop()


if __name__ == "__main__":
    main()
