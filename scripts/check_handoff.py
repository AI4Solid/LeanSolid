"""Offline checks for maintainer links, workflow contracts and site markers."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def problems():
    for name in ["AGENTS.md", "HANDOFF.md", "README.md", "CONTRIBUTING.md"]:
        if not (ROOT / name).is_file():
            yield f"Missing entry point: {name}"
    for doc in [ROOT / "AGENTS.md", ROOT / "HANDOFF.md", ROOT / "README.md",
                ROOT / "CONTRIBUTING.md", *(ROOT / "docs").glob("*.md")]:
        if not doc.is_file():
            continue
        for url in re.findall(r'\]\(([^)\s]+)\)', read(doc)):
            path = url.split("#")[0].split("?")[0]
            if path and ":" not in path and not (doc.parent / path).exists():
                yield f"{doc.name}: missing local target {path}"

    inventory = read("docs/Automation.md")
    for script in (ROOT / "scripts").rglob("*"):
        if script.suffix not in {".py", ".lean", ".cjs"}:
            continue
        rel = script.relative_to(ROOT).as_posix()
        if rel not in inventory:
            yield f"Document {rel} in docs/Automation.md"

    pages = read(".github/workflows/pages.yml")
    for token in ("fetch-depth: 0", "ref: website-blog", "path: website/Blog",
                  "workflow_dispatch:", "scripts/generate_package_changelog.py",
                  "scripts/package_summaries.json"):
        if token not in pages:
            yield f"Check Pages contract: {token}"
    order = re.findall(r"run: python3 scripts/(generate_\w+\.py)", pages)
    if order != ["generate_library_map.py", "generate_landmark_page.py",
                 "generate_library_guide.py", "generate_package_changelog.py"]:
        yield "Check Pages generator order and update the automation guide"
    for workflow in ("ci", "pages"):
        for script in re.findall(r"scripts/[\w/]+\.py", read(f".github/workflows/{workflow}.yml")):
            if not (ROOT / script).is_file():
                yield f"{workflow}: missing {script}"
    for page, names in {
        "index.html": "package-changelog metric:modules metric:declarations metric:theorems metric:landmarks",
        "guide.html": "targets metric:declarations metric:verified metric:lines metric:landmarks metric:papers metric:works",
        "LandmarkResults/index.html": "metric:landmark-rows",
        "AssistedWorks/index.html": "metric:work-rows",
    }.items():
        html = read("website/" + page)
        for key in names.split():
            start, end = f"<!-- {key} -->", f"<!-- /{key} -->"
            if html.count(start) != 1 or html.count(end) != 1 or html.find(start) >= html.find(end):
                yield f"{page}: invalid {key} marker pair"


if __name__ == "__main__":
    errors = list(problems())
    if errors:
        sys.exit("\n".join(errors))
    print("Handoff links, script inventory, workflow contracts and generated markers OK")
