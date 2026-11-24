# G1 Ievlev theorem-level comparator audit (2026-09-12)

Status: **superseded historical transcription; current primary verification
is recorded in `G1_IEVLEV_PRIMARY_RECOVERY_20260914.md`.** This note preserves
the earlier scope record but is not the authoritative primary-text audit.

## Primary source and theorem targets

* Pavel Ievlev, *Laplace Asymptotics near Stratified Minimum Sets*, arXiv:2608.02626
  (2026), [abstract and source record](https://arxiv.org/abs/2608.02626).
* The checked targets are Assumptions 2.1 and 2.3 and Theorem 3.23. Their
  current primary audit, hashes, and page locators are in
  `G1_IEVLEV_PRIMARY_RECOVERY_20260914.md`.

## Historical transcription

The following is the historical transcription used in the earlier comparison,
not a newly source-verified statement. The source recovery record
`G1_IEVLEV_SOURCE_RECOVERY_20260913.md` recovered only secondary metadata and
an indexed abstract; it did not recover Assumptions 2.1/2.3 or Theorem 3.23.
The readable v1 pages are now recovered and checked separately. The historical
text omits the material condition that Theorem 3.23 assumes the piecewise
expansions `(3.54)`; use the new primary audit for any conclusion.

The minimum set `M={f=f_0}` is assumed compact and equipped with a **finite**
`C^2` stratification.  Assumption 2.1 supplies an exterior separation (energy
gap) condition.  Assumption 2.3 supplies a finite, almost-everywhere disjoint
adapted normal-cell change-of-variables/disintegration. Theorem 3.23 sums
finitely many supplied piecewise real-Laplace expansions, with the
corresponding cell dimensions and weights; it assumes those local expansions
as premise `(3.54)`. The paper explicitly treats the adapted normal
disintegration as an input; it does not derive such a disintegration from an
arbitrary stratification.

## Four implication checks against NSR-S

1. **NSR-S ⇒ Ievlev hypotheses: no in general.**  NSR-S allows a noncompact
   sheet and a countably infinite isolated family with competing codimensions;
   compactness and finite stratification are not consequences.
2. **Ievlev hypotheses ⇒ NSR-S hypotheses: no.**  A supplied finite adapted
   disintegration does not provide an `F`-derived physical allocation,
   countable tail envelope, or nonescape estimate.
3. **Ievlev conclusion ⇒ NSR-S bounded-Lipschitz posterior law: no.**  Theorem
   3.23 is a scalar real-Laplace asymptotic assembled from supplied cells; it
   is not the ambient posterior-law statement with variable-codimension
   selection and intrinsic `G_q` control.
4. **NSR-S conclusion ⇒ Ievlev conclusion: no in general.**  NSR-S does not
   assume compactness, finiteness, or the cellwise hypotheses needed to invoke
   Theorem 3.23.

## G1 consequence

The primary comparison identifies a close structural comparator and a reason
to avoid promoting a theorem that merely assumes finite adapted cells or
tightness. It does not close the missing proof that intrinsic `G_q` is
non-equivalent to a summable atlas envelope. G1-1's Ievlev source row now
passes; G1-2 remains `in_progress`, and no novelty decision changes.


2026-09-13 bibliographic correction: the author above is corrected from the
historical initial V. using independently retrieved Semantic Scholar and
OpenAlex metadata. See `G1_IEVLEV_SOURCE_RECOVERY_20260913.md` for saved
responses and hashes. This is secondary bibliographic evidence only; the
numbered assumptions and theorem comparisons above still require a fresh
primary-text replay and are not upgraded by this correction.
