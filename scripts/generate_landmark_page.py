"""Render the Landmark Results page and homepage counts from the Markdown index."""

import csv
from datetime import date
from html import escape
from urllib.parse import quote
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
        contributor = re.search(r"^Lean formalization contributed by \[@([A-Za-z0-9-]+)\]", document, re.MULTILINE)
        entries.append((title, path, reference.replace("*", ""), coverage[0], field, description,
                        contributor.group(1) if contributor else None))
    return entries


def read_works():
    """One row per work. Submission dates refer to the LeanSolid register."""
    with (ROOT / "docs/AssistedWorks.csv").open(encoding="utf-8", newline="") as source:
        works = list(csv.DictReader(source))
    seen = set()
    for work in works:
        pdf = PurePosixPath(work["pdf"])
        if (pdf in seen or pdf.suffix != ".pdf" or pdf.is_absolute() or ".." in pdf.parts
                or not (ROOT / pdf).is_file() or not all(work.values())):
            raise ValueError(f"Invalid or duplicate work: {pdf}")
        if date.fromisoformat(work["updated"]) < date.fromisoformat(work["submitted"]):
            raise ValueError(f"Update predates submission: {pdf}")
        seen.add(pdf)
    return sorted(works, key=lambda work: work["updated"], reverse=True)


def research_metrics(entries, works):
    coverage = [entry[3] for entry in entries]
    return {
        "landmarks": str(len(entries)),
        "papers": f"{coverage.count('complete')} complete · {coverage.count('core-complete')} core complete · {coverage.count('partial')} partial",
        "works": str(len(works)),
    }


def render_works(works):
    rows = []
    for work in works:
        pdf = PurePosixPath(work["pdf"])
        folder = REPOSITORY.replace("/blob/", "/tree/") + quote(str(pdf.parent))
        url = REPOSITORY + quote(str(pdf))
        item = {key: escape(value) for key, value in work.items()}
        rows.append(
            f'            <tr>\n'
            f'              <th scope="row"><a href="{folder}">{item["title"]}</a>'
            f'<small>{item["contribution"]}</small>'
            f'<a href="{url}">Read PDF</a> · <a href="{folder}">GitHub folder</a></th>\n'
            f'              <td>{item["field"]}</td><td>{item["format"]}</td>\n'
            f'              <td><time datetime="{item["updated"]}">{item["updated"]}</time></td>\n'
            f'              <td><time datetime="{item["submitted"]}">{item["submitted"]}</time></td>\n'
            f'              <td>{item["submitter"]}</td>\n'
            f'            </tr>'
        )
    return "\n".join(rows)


def render_rows(entries):
    rows = []
    for title, path, reference, coverage, field, description, contributor in entries:
        credit = (f'<br>Lean formalization by <a href="https://github.com/{contributor}">@{contributor}</a>'
                  if contributor else "")
        entry_path = PurePosixPath("LandmarkResults") / path
        rows.append(
            f'            <tr>\n'
            f'              <th scope="row"><a href="{escape(REPOSITORY + str(entry_path))}">{escape(title)}</a>{credit}</th>\n'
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
    works = read_works()
    update_blocks(ROOT / "website/AssistedWorks/index.html",
                  {"work-rows": f"\n{render_works(works)}\n          "})
    update_blocks(ROOT / "website/index.html", research_metrics(entries, works))


if __name__ == "__main__":
    main()
