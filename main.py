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
import subprocess
import stat
from dataclasses import dataclass, field
from pathlib import Path
import sys
import tkinter as tk
from typing import Dict, List, Set, Tuple


WIKILINK_RE = re.compile(r"\[\[([^\]|#]+)")
MDLINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
WIKILINK_FULL_RE = re.compile(r"\[\[([^\]|#]+)(?:#[^\]|]*)?(?:\|[^\]]+)?\]\]")
SHIFT_MASK = 0x0001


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
        self.bg = "#0b1220"
        self.node_color = "#7cb7ff"
        self.node_stroke = "#c4e2ff"
        self.node_active_color = "#9ad79f"
        self.edge_color = "#3a516e"
        self.edge_active_color = "#86d39f"
        self.text_color = "#e8f0fb"

        root.title("Markdown Graph")
        root.configure(bg=self.bg)

        self.main_frame = tk.Frame(root, bg=self.bg)
        self.main_frame.pack(fill=tk.BOTH, expand=True)

        self.canvas = tk.Canvas(self.main_frame, width=self.width, height=self.height, bg=self.bg, highlightthickness=0)
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        self.preview_bg = "#111a2b"
        self.preview_header_fg = "#f2f7ff"
        self.preview_text_fg = "#dce9f8"
        self.preview_box_width = 360
        self.preview_rect_item: int | None = None
        self.preview_title_item: int | None = None
        self.preview_close_item: int | None = None
        self.preview_close_bounds: tuple[float, float, float, float] | None = None
        self.preview_visible = False
        self.preview_node_key: str | None = None
        self.preview_content = ""
        self.preview_link_tag_to_key: dict[str, str] = {}
        self.preview_text_widget = tk.Text(
            self.main_frame,
            bg=self.preview_bg,
            fg=self.preview_text_fg,
            insertbackground=self.preview_text_fg,
            relief=tk.FLAT,
            wrap=tk.WORD,
            padx=8,
            pady=6,
            font=("Helvetica", 10),
            borderwidth=0,
            highlightthickness=1,
            highlightbackground="#253753",
            highlightcolor="#3f7cbf",
            cursor="xterm",
        )
        self.preview_text_widget.bind("<Control-Button-1>", self._on_preview_ctrl_click)

        self.status_var = tk.StringVar(value="Ready")
        self.status_label = tk.Label(
            root,
            textvariable=self.status_var,
            bg=self.bg,
            fg="#9fb3ca",
            anchor="e",
            justify=tk.RIGHT,
            padx=10,
            pady=6,
            font=("Helvetica", 9),
        )
        self.status_label.pack(side=tk.BOTTOM, fill=tk.X)

        self.radius = 15
        self.min_node_scale = 0.75
        self.max_node_scale = 1.9
        self.min_out_degree = 0
        self.max_out_degree = 0
        self.repulsion_strength = 4200.0
        self.spring_strength = 0.02
        self.spring_length = 105.0
        # Directed attraction: pull a linked-to node toward the note that links to it.
        self.incoming_spring_strength = 0.018
        self.incoming_spring_length = 55.0
        self.spring_deadzone = 2.5
        self.max_link_distance = 230.0
        self.overstretch_strength = 0.22
        self.hard_link_distance = 210.0
        self.small_to_big_strength = 0.09
        self.small_to_big_length = 120.0
        self.big_node_threshold = 0.62
        self.big_center_strength = 0.03
        self.drag = 0.72
        self.damping_strength = 1.2
        self.max_speed = 8.0
        self.sleep_speed = 0.03
        self.sleep_force = 0.06
        self.max_graph_radius = 460.0
        self.boundary_strength = 0.02
        self.dt = 1.0
        self.sim_steps_per_frame = 8
        self.rescan_interval_ms = 5000
        self.max_force = 250.0
        self.links_visible = True

        self.node_items: Dict[str, int] = {}
        self.text_items: Dict[str, int] = {}
        self.edge_items: Dict[Tuple[str, str], int] = {}
        self.bg_dot_items: List[int] = []
        self.bg_dot_color = "#1d2b42"
        self.bg_dot_world_step = 90.0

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
        self._refresh_degree_range()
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
        self.root.bind("<l>", self._toggle_links_visibility)
        self.root.bind("<L>", self._toggle_links_visibility)
        self.status_var.set(
            "Ready | Shift-click node: open in Neovide | Double-click: preview | Ctrl-click link: open note | Press L: toggle links"
        )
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

    def _refresh_degree_range(self) -> None:
        if not self.nodes:
            self.min_out_degree = 0
            self.max_out_degree = 0
            return
        degrees = [len(n.links) for n in self.nodes]
        self.min_out_degree = min(degrees)
        self.max_out_degree = max(degrees)

    def _node_world_radius(self, node: Node) -> float:
        deg = len(node.links)
        if self.max_out_degree == self.min_out_degree:
            scale = 1.0
        else:
            t = (deg - self.min_out_degree) / (self.max_out_degree - self.min_out_degree)
            scale = self.min_node_scale + (self.max_node_scale - self.min_node_scale) * t
        return max(6.0, self.radius * scale)

    def _build_scene(self) -> None:
        for src in self.nodes:
            for dst in src.links:
                if dst not in self.graph:
                    continue
                key = (src.key, dst)
                if key not in self.edge_items:
                    line = self.canvas.create_line(
                        0, 0, 0, 0, fill=self.edge_color, width=1.4, arrow=tk.LAST, arrowshape=(11, 12, 4)
                    )
                    self.edge_items[key] = line

        for n in self.nodes:
            circle = self.canvas.create_oval(0, 0, 0, 0, fill=self.node_color, outline=self.node_stroke, width=1.6)
            text = self.canvas.create_text(0, 0, text=n.label, fill=self.text_color, font=("Helvetica", 10, "bold"))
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
            if event.state & SHIFT_MASK:
                self._open_node_in_neovide(nearest)
                self.selected_node = None
                self.press_node = None
                return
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

    def _on_preview_ctrl_click(self, event: tk.Event) -> str | None:
        index = self.preview_text_widget.index(f"@{event.x},{event.y}")
        for tag in self.preview_text_widget.tag_names(index):
            key = self.preview_link_tag_to_key.get(tag)
            if key is None:
                continue
            if key not in self.graph:
                self.status_var.set(f"Ctrl-click link: note not found ({key})")
                return "break"
            self._open_preview(key)
            self._center_on_node(key)
            self.status_var.set(f"Opened linked note: {key}")
            return "break"
        self.status_var.set("Ctrl-click: no link at cursor")
        return None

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
        nearest_d2 = float("inf")
        for n in self.nodes:
            nx, ny = self._world_to_screen(n.pos[0], n.pos[1])
            screen_r = max(6.0, self._node_world_radius(n) * self.zoom)
            dx = nx - sx
            dy = ny - sy
            d2 = dx * dx + dy * dy
            if d2 <= (screen_r * 2.0) ** 2 and d2 < nearest_d2:
                nearest_d2 = d2
                nearest = n.key
        return nearest

    def _toggle_preview(self, key: str) -> None:
        if self.preview_visible and self.preview_node_key == key:
            self.preview_visible = False
            self.preview_node_key = None
            self.preview_content = ""
            self.preview_text_widget.place_forget()
            self.status_var.set(f"Preview hidden: {key}")
            return

        self._open_preview(key)
        self.status_var.set(f"Preview shown: {key}")

    def _open_preview(self, key: str) -> None:
        node = self.graph[key]
        self.preview_content = self._load_note_preview(node)
        self.preview_visible = True
        self.preview_node_key = key
        self._render_preview_text(self.preview_content)

    def _open_node_in_neovide(self, key: str) -> None:
        node = self.graph[key]
        path = node.source_path
        if path is None or not path.exists():
            self.status_var.set(f"Shift-click: no source file for {key}")
            return
        neovide_bin = shutil.which("neovide")
        if neovide_bin is None:
            self.status_var.set("Shift-click: 'neovide' not found in PATH")
            return
        try:
            subprocess.Popen([neovide_bin, str(path)], cwd=str(self.folder))
        except OSError as exc:
            self.status_var.set(f"Shift-click: failed to open {path.name} ({exc})")
            return
        self.status_var.set(f"Opened in Neovide: {path.name}")

    def _resolve_preview_link_target(self, target: str) -> str | None:
        raw = target.strip()
        if not raw:
            return None
        if raw.startswith("http://") or raw.startswith("https://"):
            return None
        return normalize_note_name(raw.split("#")[0])

    def _render_preview_text(self, content: str) -> None:
        self.preview_text_widget.config(state=tk.NORMAL)
        self.preview_text_widget.delete("1.0", tk.END)
        self.preview_text_widget.insert("1.0", content)

        for tag in list(self.preview_link_tag_to_key):
            self.preview_text_widget.tag_delete(tag)
        self.preview_link_tag_to_key.clear()

        link_idx = 0
        for m in WIKILINK_FULL_RE.finditer(content):
            target = self._resolve_preview_link_target(m.group(1))
            if not target:
                continue
            tag = f"preview_link_{link_idx}"
            link_idx += 1
            start = f"1.0+{m.start()}c"
            end = f"1.0+{m.end()}c"
            self.preview_text_widget.tag_add(tag, start, end)
            self.preview_text_widget.tag_config(tag, foreground="#88c0d0", underline=True)
            self.preview_link_tag_to_key[tag] = target

        for m in MDLINK_RE.finditer(content):
            target = self._resolve_preview_link_target(m.group(1))
            if not target:
                continue
            tag = f"preview_link_{link_idx}"
            link_idx += 1
            start = f"1.0+{m.start()}c"
            end = f"1.0+{m.end()}c"
            self.preview_text_widget.tag_add(tag, start, end)
            self.preview_text_widget.tag_config(tag, foreground="#88c0d0", underline=True)
            self.preview_link_tag_to_key[tag] = target

        self.preview_text_widget.config(state=tk.DISABLED)

    def _center_on_node(self, key: str) -> None:
        node = self.graph[key]
        self.pan_x = self.width / 2 - node.pos[0] * self.zoom
        self.pan_y = self.height / 2 - node.pos[1] * self.zoom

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

    def _toggle_links_visibility(self, _event: tk.Event | None = None) -> None:
        self.links_visible = not self.links_visible
        state = "shown" if self.links_visible else "hidden"
        self.status_var.set(f"Links {state} | Press L to toggle")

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
        self._refresh_degree_range()
        if self.selected_node not in self.graph:
            self.selected_node = None
        if self.preview_node_key not in self.graph:
            self.preview_visible = False
            self.preview_node_key = None
            self.preview_content = ""
            self.preview_text_widget.place_forget()
        elif self.preview_visible and self.preview_node_key is not None:
            self.preview_content = self._load_note_preview(self.graph[self.preview_node_key])
            self._render_preview_text(self.preview_content)

        self.canvas.delete("all")
        self.node_items.clear()
        self.text_items.clear()
        self.edge_items.clear()
        self.bg_dot_items.clear()
        # Canvas item IDs are invalid after delete("all"), so force recreation.
        self.preview_rect_item = None
        self.preview_title_item = None
        self.preview_close_item = None
        self.preview_close_bounds = None
        self._build_scene()

    def _simulate(self, step_dt: float) -> None:
        n = len(self.nodes)
        if n <= 1:
            return

        forces = [[0.0, 0.0] for _ in range(n)]
        node_radii = [self._node_world_radius(node) for node in self.nodes]
        min_radius = min(node_radii)
        max_radius = max(node_radii)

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

        # Size hierarchy force: smaller nodes drift toward larger ones.
        for i in range(n):
            for j in range(i + 1, n):
                ri = node_radii[i]
                rj = node_radii[j]
                if abs(ri - rj) < 0.25:
                    continue
                if ri < rj:
                    small_idx, big_idx = i, j
                    small_r, big_r = ri, rj
                else:
                    small_idx, big_idx = j, i
                    small_r, big_r = rj, ri

                small = self.nodes[small_idx]
                big = self.nodes[big_idx]
                dx = big.pos[0] - small.pos[0]
                dy = big.pos[1] - small.pos[1]
                dist = math.sqrt(dx * dx + dy * dy) + 0.001
                stretch = dist - self.small_to_big_length
                if stretch <= 0.0:
                    continue

                fx = self.small_to_big_strength * stretch * (dx / dist)
                fy = self.small_to_big_strength * stretch * (dy / dist)
                small_mass = max(8.0, small_r)
                big_mass = max(12.0, big_r * 2.4)
                forces[small_idx][0] += fx / small_mass
                forces[small_idx][1] += fy / small_mass
                forces[big_idx][0] -= fx / big_mass
                forces[big_idx][1] -= fy / big_mass

        spring_pairs: set[tuple[int, int]] = set()
        for src in self.nodes:
            i = self.node_index[src.key]
            for dst_key in src.links:
                j = self.node_index.get(dst_key)
                if j is None:
                    continue
                a, b = (i, j) if i < j else (j, i)
                if (a, b) in spring_pairs:
                    continue
                spring_pairs.add((a, b))
                dst = self.nodes[j]
                dx = dst.pos[0] - src.pos[0]
                dy = dst.pos[1] - src.pos[1]
                dist = math.sqrt(dx * dx + dy * dy) + 0.001
                stretch = dist - self.spring_length
                if stretch <= self.spring_deadzone:
                    continue
                fx = self.spring_strength * stretch * (dx / dist)
                fy = self.spring_strength * stretch * (dy / dist)

                forces[i][0] += fx
                forces[i][1] += fy
                forces[j][0] -= fx
                forces[j][1] -= fy

        for src in self.nodes:
            i = self.node_index[src.key]
            for dst_key in src.links:
                j = self.node_index.get(dst_key)
                if j is None:
                    continue
                dst = self.nodes[j]
                dx = src.pos[0] - dst.pos[0]
                dy = src.pos[1] - dst.pos[1]
                dist = math.sqrt(dx * dx + dy * dy) + 0.001
                stretch = dist - self.incoming_spring_length
                if stretch <= self.spring_deadzone:
                    continue
                fx = self.incoming_spring_strength * stretch * (dx / dist)
                fy = self.incoming_spring_strength * stretch * (dy / dist)

                # Pull the destination toward the source note that contains the link.
                forces[j][0] += fx
                forces[j][1] += fy
                # Equal-and-opposite reaction prevents whole-graph drift.
                forces[i][0] -= fx
                forces[i][1] -= fy

        # Strong guardrail: linked nodes cannot drift too far apart.
        overstretch_pairs: set[tuple[int, int]] = set()
        for src in self.nodes:
            i = self.node_index[src.key]
            for dst_key in src.links:
                j = self.node_index.get(dst_key)
                if j is None:
                    continue
                a, b = (i, j) if i < j else (j, i)
                if (a, b) in overstretch_pairs:
                    continue
                overstretch_pairs.add((a, b))
                dst = self.nodes[j]
                dx = dst.pos[0] - src.pos[0]
                dy = dst.pos[1] - src.pos[1]
                dist = math.sqrt(dx * dx + dy * dy) + 0.001
                overflow = dist - self.max_link_distance
                if overflow <= 0.0:
                    continue
                fx = self.overstretch_strength * overflow * (dx / dist)
                fy = self.overstretch_strength * overflow * (dy / dist)
                forces[i][0] += fx
                forces[i][1] += fy
                forces[j][0] -= fx
                forces[j][1] -= fy

        for i, node in enumerate(self.nodes):
            if node.key == self.selected_node:
                continue

            # Big nodes act as anchors and are pulled to center.
            if max_radius > min_radius:
                size_t = (node_radii[i] - min_radius) / (max_radius - min_radius)
            else:
                size_t = 1.0
            if size_t >= self.big_node_threshold:
                forces[i][0] += (-node.pos[0]) * self.big_center_strength * size_t
                forces[i][1] += (-node.pos[1]) * self.big_center_strength * size_t

            # Soft boundary: only pull inward when a node drifts too far.
            r = math.hypot(node.pos[0], node.pos[1])
            if r > self.max_graph_radius:
                overflow = r - self.max_graph_radius
                pull = self.boundary_strength * overflow
                forces[i][0] += -(node.pos[0] / r) * pull
                forces[i][1] += -(node.pos[1] / r) * pull

            # Explicit strong velocity damping for stabilization.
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
                speed = self.max_speed

            if force_mag < self.sleep_force and speed < self.sleep_speed:
                node.vel[0] = 0.0
                node.vel[1] = 0.0

            node.pos[0] += node.vel[0]
            node.pos[1] += node.vel[1]

        # Hard cap: linked nodes cannot remain farther apart than this distance.
        hard_pairs: set[tuple[int, int]] = set()
        for src in self.nodes:
            i = self.node_index[src.key]
            for dst_key in src.links:
                j = self.node_index.get(dst_key)
                if j is None:
                    continue
                a, b = (i, j) if i < j else (j, i)
                if (a, b) in hard_pairs:
                    continue
                hard_pairs.add((a, b))
                ni = self.nodes[a]
                nj = self.nodes[b]
                dx = nj.pos[0] - ni.pos[0]
                dy = nj.pos[1] - ni.pos[1]
                dist = math.sqrt(dx * dx + dy * dy) + 0.001
                if dist <= self.hard_link_distance:
                    continue
                excess = dist - self.hard_link_distance
                ux = dx / dist
                uy = dy / dist
                shift = excess * 0.5
                ni.pos[0] += ux * shift
                ni.pos[1] += uy * shift
                nj.pos[0] -= ux * shift
                nj.pos[1] -= uy * shift

    def _redraw(self) -> None:
        edge_width = max(1.0, min(2.4, self.zoom * 1.2))
        node_world_radius = {node.key: self._node_world_radius(node) for node in self.nodes}
        active_key = self.preview_node_key if self.preview_visible else None
        self._draw_background_pattern()

        for (src, dst), line_id in self.edge_items.items():
            na = self.graph[src]
            nb = self.graph[dst]
            ax, ay = self._world_to_screen(na.pos[0], na.pos[1])
            bx, by = self._world_to_screen(nb.pos[0], nb.pos[1])
            dx = bx - ax
            dy = by - ay
            dist = math.hypot(dx, dy)
            if dist > 0.001:
                ux = dx / dist
                uy = dy / dist
                src_pad = max(6.0, node_world_radius[src] * self.zoom) * 0.9
                dst_pad = max(6.0, node_world_radius[dst] * self.zoom) * 0.9
                sx = ax + ux * src_pad
                sy = ay + uy * src_pad
                ex = bx - ux * dst_pad
                ey = by - uy * dst_pad
            else:
                sx, sy, ex, ey = ax, ay, bx, by
            self.canvas.coords(line_id, sx, sy, ex, ey)
            is_active = active_key is not None and src == active_key
            self.canvas.itemconfig(
                line_id,
                width=(edge_width + 0.4 if is_active else edge_width),
                fill=(self.edge_active_color if is_active else self.edge_color),
                arrowshape=(max(8, int(10 * self.zoom)), max(9, int(11 * self.zoom)), max(3, int(4 * self.zoom))),
            )
            self.canvas.itemconfig(line_id, state=(tk.NORMAL if self.links_visible else tk.HIDDEN))

        for node in self.nodes:
            x, y = self._world_to_screen(node.pos[0], node.pos[1])
            r = max(6.0, node_world_radius[node.key] * self.zoom)
            self.canvas.coords(self.node_items[node.key], x - r, y - r, x + r, y + r)
            self.canvas.coords(self.text_items[node.key], x, y + r + 12)
            is_active = active_key is not None and node.key == active_key
            self.canvas.itemconfig(
                self.node_items[node.key],
                fill=(self.node_active_color if is_active else self.node_color),
                width=(2.2 if is_active else 1.6),
            )
            self.canvas.itemconfig(self.text_items[node.key], fill=self.text_color)

        self._draw_preview_overlay()

    def _draw_background_pattern(self) -> None:
        min_wx, min_wy = self._screen_to_world(0, 0)
        max_wx, max_wy = self._screen_to_world(self.width, self.height)
        if min_wx > max_wx:
            min_wx, max_wx = max_wx, min_wx
        if min_wy > max_wy:
            min_wy, max_wy = max_wy, min_wy

        step = self.bg_dot_world_step
        ix0 = math.floor(min_wx / step) - 1
        ix1 = math.ceil(max_wx / step) + 1
        iy0 = math.floor(min_wy / step) - 1
        iy1 = math.ceil(max_wy / step) + 1

        points: List[tuple[float, float]] = []
        for ix in range(ix0, ix1 + 1):
            wx = ix * step
            for iy in range(iy0, iy1 + 1):
                wy = iy * step
                sx, sy = self._world_to_screen(wx, wy)
                if -20 <= sx <= self.width + 20 and -20 <= sy <= self.height + 20:
                    points.append((sx, sy))

        dot_r = max(1.0, min(2.0, 1.0 + self.zoom * 0.2))
        while len(self.bg_dot_items) < len(points):
            self.bg_dot_items.append(
                self.canvas.create_oval(0, 0, 0, 0, fill=self.bg_dot_color, outline="", width=0)
            )

        for i, (sx, sy) in enumerate(points):
            dot_id = self.bg_dot_items[i]
            self.canvas.coords(dot_id, sx - dot_r, sy - dot_r, sx + dot_r, sy + dot_r)
            self.canvas.itemconfig(dot_id, state=tk.NORMAL)
            self.canvas.tag_lower(dot_id)

        for i in range(len(points), len(self.bg_dot_items)):
            self.canvas.itemconfig(self.bg_dot_items[i], state=tk.HIDDEN)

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
            if self.preview_close_item is not None:
                self.canvas.itemconfig(self.preview_close_item, state=tk.HIDDEN)
            self.preview_close_bounds = None
            self.preview_text_widget.place_forget()
            return

        if self.preview_rect_item is None:
            self.preview_rect_item = self.canvas.create_rectangle(
                left, top, right, bottom, fill=self.preview_bg, outline="#2f4b70", width=1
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

        text_left = left + 10
        text_top = top + 34
        text_width = max(120, self.preview_box_width - 20)
        text_height = max(80, (bottom - top) - 44)
        self.preview_text_widget.place(x=text_left, y=text_top, width=text_width, height=text_height)
        self.preview_text_widget.lift()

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
