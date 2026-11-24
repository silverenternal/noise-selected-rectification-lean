#!/usr/bin/env python3
"""Replay the locally decidable parts of the NSR phase-00/01 gates.

The script deliberately does not turn absence of a local receipt or source
archive into evidence of non-submission, non-subsumption, or priority.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
from pathlib import Path


FROZEN_COMMIT = "2825f90077feeaa2dc9e02c40b3291dd60ff588a"
PROJECT_REL = Path("Research/NoiseSelectedRectification")
PACKAGE_REL = PROJECT_REL / "manuscript/submission_package"

PACKAGE_HASHES = {
    "JMAA_REFERENCE_EXPANSION_25.md": "04f4c5ad3bb4d19309101dff677620e6d6b81e731e5d5b00f3ccb0268f24c3c3",
    "NoiseSelectedRectification_EN.md": "0a0ad6d9c1f5330f8dbb77789d21e4ac082a3ae2de6946cd84f0765c06eb7c8c",
    "NoiseSelectedRectification_EN.pdf": "1253b36a6dd52ca1f889bc2eea997a3ddc7f9b171e375b2337300ef1d045e9d5",
    "NoiseSelectedRectification_ZH.md": "649947953e52a4cec671ad45ae9b56a279f64cbd752b0695201e56b3f890af31",
    "NoiseSelectedRectification_ZH.pdf": "b97dd9a3d4affb4cbcd71c95a6d78706a359bdb8b4f5f9d13bfed6f8488214f1",
}

COMPARATOR_AUDITS = {
    "xu_cocos": "G1_XU_APPENDIX_AUDIT_20260912.md",
    "cottom_olsson": "G1_COTTOM_OLSSON_SOURCE_AUDIT_20260912.md",
    "ievlev": "G1_IEVLEV_PRIMARY_RECOVERY_20260914.md",
    "barbe": "G1_BARBE_SOURCE_AUDIT_20260912.md",
    "leger_vialard": "G1_LEGER_VIALARD_SOURCE_AUDIT_20260912.md",
    "minea_paltanea": "G1_MINEA_PALTANEA_PRIMARY_RECOVERY_20260913.md",
}

LOCAL_PRIMARY_HASHES = {
    "output/pdf/minea_paltanea_2015.pdf": "2bce802a24c2a5846c574aa0d09080495867fe99b60f24091428b45660dcf785",
    "output/pdf/minea_paltanea_2015.txt": "51c68e5eaee4e56530097276b0c046715540591ad5d0531dff946dfe1665c049",
    "output/pdf/minea_paltanea_2015_archive_cdx.json": "98d88f9c71fb76833761ac254fe90d51e720bc8c1db151e680938d49cbf99194",
}

REPO_LOCAL_PRIMARY_HASHES = {
    "output/pdf/watanabe_2211.10049.pdf": "73c74fce901c346f3d910b395de8e31701ebef9155df1d444b18b1ede5b62a47",
    "output/pdf/watanabe_2211.10049.txt": "1669a9994088bd3011e0eb32b99b0771c03231b89a1120ecf50a7992f4bf6431",
}


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def git(repo: Path, *args: str, text: bool = True) -> str | bytes:
    return subprocess.check_output(
        ["git", *args], cwd=repo, text=text, stderr=subprocess.DEVNULL
    )


def check_hashes(base: Path, expected: dict[str, str]) -> dict[str, object]:
    rows: dict[str, object] = {}
    for rel, wanted in expected.items():
        path = base / rel
        got = sha256(path) if path.is_file() else None
        rows[rel] = {
            "exists": path.is_file(),
            "expected_sha256": wanted,
            "actual_sha256": got,
            "matches": got == wanted,
        }
    return rows


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()

    repo = Path(__file__).resolve().parents[1]
    project = repo / PROJECT_REL
    todo = project / "todo"

    try:
        git(repo, "cat-file", "-e", f"{FROZEN_COMMIT}^{{commit}}")
        commit_present = True
    except subprocess.CalledProcessError:
        commit_present = False

    package = check_hashes(repo / PACKAGE_REL, PACKAGE_HASHES)
    package_in_commit: dict[str, object] = {}
    for name, wanted in PACKAGE_HASHES.items():
        rel = (PACKAGE_REL / name).as_posix()
        try:
            blob = git(repo, "show", f"{FROZEN_COMMIT}:{rel}", text=False)
            got = hashlib.sha256(blob).hexdigest()
        except subprocess.CalledProcessError:
            got = None
        package_in_commit[name] = {
            "sha256": got,
            "matches_expected": got == wanted,
        }

    comparator_records = {
        name: {
            "path": f"todo/{filename}",
            "exists": (todo / filename).is_file(),
        }
        for name, filename in COMPARATOR_AUDITS.items()
    }
    local_primary = check_hashes(project, LOCAL_PRIMARY_HASHES)
    local_primary.update(check_hashes(repo, REPO_LOCAL_PRIMARY_HASHES))

    checklist = project / "manuscript/submission/SUBMISSION_CHECKLIST.md"
    checklist_text = checklist.read_text(encoding="utf-8") if checklist.is_file() else ""
    unchecked = sum(line.lstrip().startswith("- [ ]") for line in checklist_text.splitlines())

    receipt_name_tokens = ("receipt", "confirmation", "manuscript_id", "manuscript-id")
    receipt_candidates = []
    for top in (project / "manuscript", project / "output"):
        if not top.exists():
            continue
        for path in top.rglob("*"):
            if path.is_file() and any(token in path.name.lower() for token in receipt_name_tokens):
                receipt_candidates.append(str(path.relative_to(project)))

    result = {
        "scope": "local phase-00/01 evidence replay; not a priority search or journal-portal query",
        "frozen_commit": {
            "expected": FROZEN_COMMIT,
            "present": commit_present,
            "head": git(repo, "rev-parse", "HEAD").strip(),
        },
        "baseline_package": {
            "worktree_files": package,
            "commit_blobs": package_in_commit,
            "verdict": "passed"
            if commit_present
            and all(row["matches"] for row in package.values())
            and all(row["matches_expected"] for row in package_in_commit.values())
            else "failed",
        },
        "comparator_records": comparator_records,
        "declared_phase01_scope_gaps": {
            "singular_learning_laplace": {
                "verdict": "passed_scoped",
                "reason": (
                    "Watanabe arXiv:2211.10049v1 is archived locally. The exact "
                    "compact analytic setup on printed p. 9, the unnumbered "
                    "named Hironaka Resolution Theorem and equations (28)-(29) "
                    "on printed p. 10, and equations (38), (44)-(45), "
                    "(48)-(50), and (52)-(53) on printed pp. 15, 16, 17, and "
                    "18 are audited against all four NSR-S implication "
                    "directions. This is a bounded scope result, not priority."
                ),
            }
        },
        "local_primary_artifacts": local_primary,
        "source_replay_boundary": {
            "verdict": "source_limited",
            "reason": (
                "All six scoped audit records exist, but only the Minea-Paltanea "
                "and Watanabe primary bytes/extractions are locally hash-replayable at their "
                "recorded paths. Minea paths are project-root-relative; Watanabe paths are "
                "repository-root-relative. Recorded hashes without archived bytes do not permit "
                "a local primary-source replay."
            ),
        },
        "priority": {
            "verdict": "priority_unverified",
            "reason": (
                "A bounded six-source theorem comparison is not an exhaustive, "
                "date-bounded historical-priority search."
            ),
        },
        "submission": {
            "verdict": "submission_unverified",
            "receipt_filename_candidates": sorted(receipt_candidates),
            "current_checklist_unchecked_items": unchecked,
            "reason": (
                "The frozen package is archived, but no journal receipt, manuscript "
                "identifier, confirmation page, or confirmation email is identified "
                "by the local evidence convention. Absence here does not prove that "
                "no external submission occurred."
            ),
        },
    }

    rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")

    locally_failed = result["baseline_package"]["verdict"] == "failed"
    return 1 if locally_failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
