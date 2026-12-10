"""Render the Landmark Results page and homepage counts from the Markdown index."""

from html import escape
from pathlib import Path, PurePosixPath
import re


ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "https://github.com/AI4Solid/LeanSolid/blob/main/"
ROW = re.compile(r"^\| \[([^\]]+)\]\(([^)]+/README\.md)\) \| (.+?) \| (.+?) \|\s*$", re.MULTILINE)
COVERAGE_LABELS = {"complete": "Complete", "core-complete": "Core results complete", "partial": "Partial"}


def read_metadata(document, field, path):
    matches = re.findall(rf"^\*\*{field}:\*\* (.+)$", document, re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"Expected one {field} line in {path}")
    return matches[0]


def read_landmarks():
    directory = ROOT / "LandmarkResults"
    index = (directory / "README.md").read_text(encoding="utf-8")
    entries = []
    seen = set()
    for title, path, reference, _ in ROW.findall(index):
        if path in seen:
            raise ValueError(f"Duplicate landmark entry: {path}")
        seen.add(path)
        document = (directory / path).read_text(encoding="utf-8")
        coverage = re.findall(r"<!-- metrics-paper: ([^ ]+) -->", document)
        if len(coverage) != 1 or coverage[0] not in COVERAGE_LABELS:
            raise ValueError(f"Expected one valid coverage marker in {path}")
        field = read_metadata(document, "Field", path)
        description = read_metadata(document, "Brief description", path)
        entries.append((title, path, reference.replace("*", ""), coverage[0], field, description))
    return entries


def render_rows(entries):
    rows = []
    for title, path, reference, coverage, field, description in entries:
        entry_path = PurePosixPath("LandmarkResults") / path
        rows.append(
            f'            <tr>\n'
            f'              <th scope="row"><a href="{escape(REPOSITORY + str(entry_path))}">{escape(title)}</a></th>\n'
            f'              <td>{escape(reference)}</td>\n'
            f'              <td>{COVERAGE_LABELS[coverage]}</td>\n'
            f'              <td>{escape(field)}</td>\n'
            f'              <td>{escape(description)}</td>\n'
            f'            </tr>'
        )
    return "\n".join(rows)


def update_blocks(path, values):
    html = path.read_text(encoding="utf-8")
    for key, value in values.items():
        html, count = re.subn(
            rf"(<!-- metric:{key} -->).*?(<!-- /metric:{key} -->)",
            lambda match: match[1] + value + match[2], html, flags=re.DOTALL,
        )
        if count != 1:
            raise ValueError(f"Expected one {key} block in {path}")
    path.write_text(html, encoding="utf-8", newline="\n")


def main():
    entries = read_landmarks()
    counts = {status: str(sum(entry[3] == status for entry in entries)) for status in COVERAGE_LABELS}
    counts["landmarks"] = str(len(entries))
    update_blocks(ROOT / "website/LandmarkResults/index.html",
                  {**counts, "landmark-rows": f"\n{render_rows(entries)}\n          "})
    update_blocks(ROOT / "website/index.html", {
        "landmarks": counts["landmarks"],
        "papers": f'{counts["complete"]} complete · {counts["core-complete"]} core complete · '
                  f'{counts["partial"]} partial',
    })


if __name__ == "__main__":
    main()
