# Global 00→05 ledger audit (2026-09-12)

This audit checks that the coarse execution ledger, the final-gate checklist,
the phase-status narrative, and the finer `todo.json` index describe the same
current repository state. It is an evidence-consistency check; it does not
promote any research gate.

## Checks performed

- Parsed `todo.json` with `python3 -m json.tool`: exit 0.
- Resolved every file reference in the ledger and phase documents relative to
  its containing document (and project root for root-level Lean/source files):
  no missing evidence file was found.
- Compared status rows against the current index:
  - G0-1/G0-2 are `passed` and have the reproducibility records;
  - G1-1/G1-2 and G2-1/G2-2/G2-3 are `in_progress`;
  - G3-1/G3-2/G4-1 are `blocked` with explicit blocker evidence;
  - `todo.json` remains N0/N4/N5 `completed`, N1/N2 `in_progress`, and
    N3/N6 `pending`.
- Ran `git diff --check`: exit 0.

## Consistency decisions

The local Lean atoms and witness/calibration files are listed as supporting
evidence only. Their successful checks do not alter the corresponding generic
G1/G2/G3/G4 statuses. The Minea source-fetch limitation and the missing
non-equivalence, nonlinear coarea, physical-cell tail, posterior-limit,
operator-domain, and global estimate obligations remain visible in the linked
blocker records.

The relative Markdown links in this directory resolve from `todo/`; references
to root-level Lean and source files resolve from the project root. No stale
status or broken evidence link was found during this audit.

The audit also includes the later nodes `P2NSRSAreaSqueezeNeighborhood` and
`P2BareCellEnvelope`: their focused evidence is linked in the ledger and the
expanded default-library build. The bare-envelope separation subroute is
explicitly recorded as `failed` in the ledger's subnode table; this does not
change the parent G1-2 status because the prescribed physical-majorant
predicate is still unspecified.


The conditional analytic schema in `P2NSRSPhysicalMajorant.lean` now uses a noise-dependent likelihood and finite ENNReal envelope total. It yields finite restricted mass and uniform normalized tails; the geometric comparator and generic F-side derivation remain open. Current evidence is in `P2_G2_PHYSICAL_MAJORANT_RESTRICTION_EVIDENCE_20260912.md`. Its explicit audit import and declaration checks raise the verified boundary to 9819; the earlier 9776-declaration run did not cover this module.
