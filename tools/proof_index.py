"""Refresh documentation references and export indexed declaration locations for the paper."""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
INDEX = PROJECT / "proof-index.tsv"
DOCUMENTS = (PROJECT / "README.md", PROJECT / "PROOF.md")
COMMAND = re.compile(
    r"^(?:@\[[^\]]*\]\s+)?(?:noncomputable )?"
    r"(namespace|end|theorem|lemma|structure|inductive|abbrev|def) ([\w.']+)"
)
COMMENT = re.compile(r"/-|-/")
DOC_REFERENCE = re.compile(
    r"^\[([\w.']+)\]: ReasonSpace/\S*\.lean#L\d+$", re.MULTILINE
)
DOC_INLINE = re.compile(r"\]\([^)\s]*\.lean#L\d+\)")


def locations(source: Path, names: set[str]) -> dict[str, str]:
    """Resolve indexed names using the namespace scopes of the proof files."""
    found: dict[str, str] = {}
    for path in source.rglob("*.lean"):
        scopes: list[str] = []
        depth = 0
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if depth or "/-" in line:
                for delimiter in COMMENT.findall(line.partition("--")[0]):
                    depth += 1 if delimiter == "/-" else -1
                continue
            if line.startswith((" ", "--")) or not (cmd := COMMAND.match(line)):
                continue
            kind, local = cmd.groups()
            if kind == "namespace":
                scopes.append(local)
            elif kind == "end":
                if scopes and scopes[-1] == local:
                    scopes.pop()
            else:
                name = ".".join([*scopes, local])
                if name in names:
                    if name in found:
                        raise SystemExit(f"Ambiguous Lean declaration {name}")
                    found[name] = f"{path.relative_to(PROJECT).as_posix()}#L{number}"
    if missing := names - found.keys():
        raise SystemExit("Missing Lean declarations: " + ", ".join(sorted(missing)))
    return found


def update_document(markdown: str) -> str:
    """Point each reference definition at its declaration's current line."""
    if DOC_INLINE.search(markdown):
        raise SystemExit(
            "Use a reference link named by declaration for line anchors in the documentation"
        )
    names = set(DOC_REFERENCE.findall(markdown))
    targets = locations(PROJECT / "ReasonSpace", names)

    def replace(match: re.Match[str]) -> str:
        target = targets[match[1]]
        return f"[{match[1]}]: {target}"

    return DOC_REFERENCE.sub(replace, markdown)


def paper_links() -> dict[str, str]:
    """Resolve the public proof index without depending on the paper checkout."""
    entries: dict[str, str] = {}
    for row in INDEX.read_text(encoding="utf-8").splitlines():
        label, _, name = row.partition("\t")
        if not label or not name or "\t" in name or label in entries:
            raise SystemExit(f"Invalid or duplicate proof index entry: {row}")
        entries[label] = name
    targets = locations(PROJECT / "ReasonSpace", set(entries.values()))

    return {label: targets[name] for label, name in entries.items()}


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--check"], ["--json"]):
        raise SystemExit("Usage: python3 tools/proof_index.py [--check | --json]")
    links = paper_links()
    if "--json" in sys.argv:
        print(json.dumps(links))
    else:
        for document in DOCUMENTS:
            original = document.read_text(encoding="utf-8")
            updated = update_document(original)
            if original != updated:
                if "--check" in sys.argv:
                    raise SystemExit("Run python3 tools/proof_index.py to refresh documentation links")
                document.write_text(updated, encoding="utf-8")
                print(f"Refreshed {document.name}")
