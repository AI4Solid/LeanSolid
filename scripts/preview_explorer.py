"""Produce an offline, single-file preview from the same published assets."""
from pathlib import Path
import base64

root = Path(__file__).resolve().parents[1]
site = root / "website/TheoremExplorer"
page = (site / "index.html").read_text(encoding="utf8")
for href in ("../assets/site.css", "explorer.css"):
    page = page.replace(f'<link rel="stylesheet" href="{href}">',
                        "<style>" + (site / href).read_text(encoding="utf8") + "</style>")
page = page.replace('<script defer src="libraries.js"></script>',
                    "<script>" + (site / "libraries.js").read_text(encoding="utf8") + "</script>")
page = page.replace('<script defer src="explorer.js"></script>', "")
data = base64.b64encode((site / "theorems.json").read_bytes()).decode()
js = (site / "explorer.js").read_text(encoding="utf8")
js = js.replace('fetch("theorems.json")', 'fetch(document.querySelector("[download]").href)')
page = page.replace('href="theorems.json" download', f'href="data:application/json;base64,{data}" download="theorems.json"')
page = page.replace('href="../', 'href="https://ai4solid.github.io/LeanSolid/')
target = root / ".lake/TheoremExplorer.html"
target.parent.mkdir(exist_ok=True)
target.write_text(page.replace("</body>", "<script>" + js + "</script></body>"), encoding="utf8")
print(target)
