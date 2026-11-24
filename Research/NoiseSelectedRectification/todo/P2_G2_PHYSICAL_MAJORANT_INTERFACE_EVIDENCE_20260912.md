# Conditional majorant interface evidence — 2026-09-12

Update 2026-09-13: the conditional theorems remain verified, but their use as
a required generic fixed-physical-domain envelope has been **retired**.
`G1_2_MINEA_MAJORANT_TRANSLATION_EVIDENCE_20260913.md` records a Lean-checked
quadratic Gaussian obstruction and the correct rescaled-coordinate or
cell-integral alternative. This is distinct from retiring the NSR-S target.

The module `P2NSRSPhysicalMajorant.lean` now specifies a **conditional analytic
schema**, not a frozen geometric comparator or an instance of arbitrary NSR-S.
Its likelihood is `g ε`, the noise window is `0 < ε < epsilonMax`, and the
finite positive scale normalizes `g ε` before domination by one fixed
measurable envelope family. Cells form an exact measurable disjoint partition
of `S`. The likelihood has explicit a.e. measurability fields.

Total envelope mass is `(∑' i, allocatedMass P i) ≠ ∞`. ENNReal `Summable`
is automatic and cannot encode finite total mass. The old
`allocatedMass_summable` projection was removed; the live declaration is
`allocatedMass_tsum_ne_top`. Each `ownerMass i` must be a cell budget;
repeating a full owner mass for infinitely many child cells is invalid.

## Validation and corrections

Focused `lake env lean Research/NoiseSelectedRectification/P2NSRSPhysicalMajorant.lean`
exited 0. All printed declarations depend only on `propext`,
`Classical.choice`, and `Quot.sound`. The focused Lake target builds its olean.
Current integrated audit evidence and exact source hash are recorded in
[P2_G2_PHYSICAL_MAJORANT_RESTRICTION_EVIDENCE_20260912.md](P2_G2_PHYSICAL_MAJORANT_RESTRICTION_EVIDENCE_20260912.md).

Earlier claims that the 9776-declaration scan covered this module were wrong:
the audit script did not import it. `scripts/NSRTrustedBoundary.lean` now imports
it explicitly and asserts that the schema and two key results are loaded.
The previous count remains historical evidence for the earlier imported set.

The fixed-`g` schema was also too strong for a vanishing noise scale: it would
force fixed nonzero cell mass to vanish. It has been replaced by `g ε` and a
common small-noise window. None of these changes supplies an F-derived chart,
Jacobian/prior formula, coarea identity, or geometric comparator. G1-2 and
G2-2 stay `in_progress`.
