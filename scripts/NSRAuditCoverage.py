#!/usr/bin/env python3
"""Check literal ledger Lean citations against the local audit import graph.

This checks source coverage, not Lean validity or mathematical gate status.
Run Lake builds and NSRTrustedBoundary.lean separately for kernel/axiom checks.
Dependency-package sources and uncited scratch files are outside this scan.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write the coverage snapshot as JSON")
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[1]
    project = repo / "Research/NoiseSelectedRectification"
    ledger = project / "todo/05_execution_ledger.md"
    audit = repo / "scripts/NSRTrustedBoundary.lean"
    citations = sorted(set(re.findall(r"`([\w./-]+\.lean)`", ledger.read_text())))
    # Candidates explicitly marked retired/unsupported by the execution
    # ledger remain auditable as files but are intentionally outside the
    # trusted import closure (for example, a module importing a `sorryAx`
    # interface). Keep them visible in the snapshot while excluding them from
    # the uncovered-source failure.
    disposition_exclusions = {
        "Research/NoiseSelectedRectification/P2NSRSFiniteAllocatedSliceRectangleRefinement.lean",
        "Research/NoiseSelectedRectification/P3G3_1StaticWeakNonuniqueness20260918.lean",
    }
    cited = set()
    missing = []
    for citation in citations:
        path = next((base / citation for base in (ledger.parent, project, repo, repo / "scripts")
                     if (base / citation).is_file()), None)
        if path is None:
            missing.append(citation)
        else:
            cited.add(path.resolve())

    lakefile = repo / "lakefile.lean"
    visited = {lakefile.resolve()} if lakefile.is_file() else set()
    pending = [audit]
    # The trusted boundary imports the core theory, while the lakefile roots
    # are the authoritative registered extension set.  Include both graphs so
    # registered modules cannot be reported as uncovered merely because the
    # driver does not import them directly.
    if lakefile.is_file():
        for module in re.findall(r"`([A-Za-z0-9_.]+)", lakefile.read_text()):
            if module.startswith("Research."):
                pending.append(repo / (module.replace(".", "/") + ".lean"))
    while pending:
        path = pending.pop().resolve()
        if path in visited or not path.is_file():
            continue
        visited.add(path)
        for line in path.read_text().splitlines():
            match = re.match(r"^(?:public )?import\s+(.+)", line)
            if match:
                for module in match[1].split("--", 1)[0].split():
                    if re.fullmatch(r"\w+(?:\.\w+)*", module):
                        pending.append(repo / (module.replace(".", "/") + ".lean"))

    excluded = sorted(str(path.relative_to(repo)) for path in cited
                      if str(path.relative_to(repo)) in disposition_exclusions)
    uncovered = sorted(str(path.relative_to(repo)) for path in cited - visited
                       if str(path.relative_to(repo)) not in disposition_exclusions)
    snapshot = {
        "scope": "Literal ledger Lean citations; local source import closure only",
        "lean_citation_count": len(citations),
        "unique_cited_sources": len(cited),
        "local_import_closure_size": len(visited),
        "missing_cited_files": missing,
        "uncovered_cited_sources": uncovered,
        "disposition_excluded_cited_sources": excluded,
        "sha256": {
            str(path.relative_to(repo)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(cited | {ledger, audit, Path(__file__).resolve(),
                                       project / "todo.json",
                                       project / "todo/FINAL_GATE_CHECKLIST_20260912.md"})
        },
    }
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(snapshot, indent=2) + "\n")
    if missing or uncovered:
        raise SystemExit(f"NSR audit coverage failed: missing={missing}, uncovered={uncovered}")
    print(f"NSR audit coverage: {len(cited)} cited Lean sources, "
          f"{len(visited)} local sources in import closure, 0 missing, 0 uncovered")


if __name__ == "__main__":
    main()
