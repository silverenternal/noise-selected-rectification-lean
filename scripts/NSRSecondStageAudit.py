#!/usr/bin/env python3
"""Machine-check the active second-stage TODO/evidence boundary."""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "Research" / "NoiseSelectedRectification"
TODO = PROJECT / "todo.json"

data = json.loads(TODO.read_text())
scope = data.get("active_scope", "")
required_exclusions = ("QTDS", "JMAA", "R4", "R7")
if not all(word in scope for word in required_exclusions):
    raise SystemExit("active_scope does not explicitly exclude preceding-stage archives")

allowed = {"completed", "in_progress", "blocked", "retired", "pending", "failed"}
active_ids = {"N0", "N1", "N2", "N3", "N4", "N5", "N6"}
tasks = {task["id"]: task for task in data.get("active_tasks", [])}
missing_tasks = sorted(active_ids - tasks.keys())
if missing_tasks:
    raise SystemExit(f"missing active tasks: {missing_tasks}")

malformed = []
pending_children = []
evidence_refs = set()
for task in tasks.values():
    if task.get("status") not in allowed:
        malformed.append((task["id"], "task status"))
    for item in task.get("blocked_interfaces") or []:
        if not isinstance(item, dict):
            malformed.append((task["id"], "non-object blocked interface"))
            continue
        if any(key not in item for key in ("id", "status", "reason", "evidence", "next_action")):
            malformed.append((task["id"], f"incomplete blocked interface {item.get('id')}"))
        if item.get("status") not in {"blocked", "retired"}:
            malformed.append((task["id"], f"invalid interface status {item.get('id')}"))
    for entry in task.get("evidence") or []:
        evidence_refs.update(re.findall(r"todo/[A-Za-z0-9_./-]+\.(?:md|lean|json|pdf)", str(entry)))
    if task["id"] != "N6":
        for entry in task.get("completed_substeps") or []:
            if isinstance(entry, dict) and entry.get("status") in {"pending", "failed"}:
                pending_children.append((task["id"], entry))

missing_paths = sorted(path for path in evidence_refs if not (PROJECT / path).exists())
recursive_refs = set(re.findall(r"todo/[A-Za-z0-9_./-]+\.(?:md|lean|json|pdf)",
                                json.dumps(data, ensure_ascii=False)))
recursive_missing = sorted(path for path in recursive_refs if not (PROJECT / path).exists())
retired_source_name = "P2N3AffineExactProportionalRatio20260926.lean"
if retired_source_name in recursive_refs:
    # A retired source is documented but deliberately excluded from the trusted
    # import closure; it must not silently turn into an active citation.
    raise SystemExit("retired proportional-ratio source must not be a recursive active citation")
if malformed or pending_children or missing_paths or recursive_missing:
    raise SystemExit(json.dumps({"malformed": malformed, "pending_children": pending_children,
                                 "missing_paths": missing_paths,
                                 "recursive_missing_paths": recursive_missing}, ensure_ascii=False))

print(json.dumps({
    "scope": "second-stage N1/N2/N3 with N0/N4/N5 checkpoints and N6 gate",
    "tasks": {key: tasks[key].get("status") for key in sorted(tasks)},
    "evidence_paths_checked": len(evidence_refs),
    "recursive_paths_checked": len(recursive_refs),
    "missing_evidence_paths": 0,
    "malformed_blocked_interfaces": 0,
    "pending_child_tasks": 0,
}, ensure_ascii=False, indent=2))
