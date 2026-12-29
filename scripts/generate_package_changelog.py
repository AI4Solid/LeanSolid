"""Render package changes from the checked-out revision for GitHub Pages."""
from collections import defaultdict
from datetime import date
from html import escape
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PATHS = [":(glob)LeanSolid/**/*.lean", "LeanSolid.lean", "lakefile.toml",
         "lakefile.lean", "lake-manifest.json", "lean-toolchain"]
START = "<!-- package-changelog -->"
END = "<!-- /package-changelog -->"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, encoding="utf-8")


def render():
    if git("rev-parse", "--is-shallow-repository").strip() == "true":
        raise RuntimeError("Package history needs a full checkout (fetch-depth: 0)")
    summaries = {}
    for ids, text in json.loads(Path(__file__).with_name("package_summaries.json").read_text(
            encoding="utf-8")):
        for prefix in ids.split():
            summaries[prefix] = text
    days = defaultdict(lambda: defaultdict(list))
    history = git("log", "--no-merges", "--format=%as %H %s", "HEAD", "--", *PATHS)
    for line in history.splitlines():
        day, sha, subject = line.split(" ", 2)
        text = summaries.get(sha[:7], subject or "Package update")
        days[day][text].append(sha)
    rows = []
    for day in sorted(days, reverse=True):
        label = date.fromisoformat(day).strftime("%b %d, %Y")
        entries = []
        for text, hashes in days[day].items():
            links = " · ".join(
                f'<a href="https://github.com/AI4Solid/LeanSolid/commit/{sha}">{sha[:7]}</a>'
                for sha in hashes)
            entries.append(f'<div>{escape(text)} <small>{links}</small></div>')
        rows.append(f'<li><time datetime="{day}">{label}</time><div>{"".join(entries)}</div></li>')
    return "\n".join(rows)


if __name__ == "__main__":
    rows = render()
    if sys.argv[1:] == ["--rows"]:
        sys.stdout.buffer.write(rows.encode("utf-8"))
    else:
        page = ROOT / "website/index.html"
        html = page.read_text(encoding="utf-8")
        before, rest = html.split(START)
        _, after = rest.split(END)
        page.write_text(before + START + "\n" + rows + "\n" + END + after, encoding="utf-8")
