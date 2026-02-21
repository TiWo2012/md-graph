# md-graph

A simple Obsidian-like markdown graph viewer written in Python + Tkinter.

## Features

- Scans `.md` and `.org` files recursively
- Parses wiki links like `[[Note]]`
- Parses markdown links like `[label](path/to/note.md)`
- Draws a force-directed graph of note relationships
- Opens notes in Neovide and supports inline note previews

## Requirements

- Python 3.10+
- Tkinter (usually included with standard Python installs)

## Run

```bash
python3 main.py [folder]
```

Examples:

```bash
python3 main.py .
python3 main.py examples
```

## Install as command (Linux)

```bash
python3 main.py --install
markdown-graph [folder]
```

## Controls

- Drag node: move node
- Double-click node: open preview
- Ctrl-click link in preview: jump to linked note
- Shift-click node: open note in Neovide
- Right-drag or middle-drag: pan
- Mouse wheel: zoom
- `L`: toggle link visibility

## Example notes

- `examples/magic/magic.md`
- `examples/public/public.md`
- `examples/soupp/soupp.md`
- `examples/test/test.md`
