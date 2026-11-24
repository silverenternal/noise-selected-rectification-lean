# G1-1 Xu/CoCoS Appendix A audit (2026-09-12)

Status: **audited from source; historical G1-1 status superseded by
`G1_IEVLEV_PRIMARY_RECOVERY_20260914.md`**. This note is a source check, not a
historical-priority or correctness certification.

## Reproducible source anchor

The arXiv source for `2606.04804` was fetched from
`https://export.arxiv.org/src/2606.04804` on 2026-09-12 and unpacked as
`Preprint2027.tex`.  The downloaded gzip SHA-256 was
`2b0731f5124cf5daaded41cadd9031994488f277b0e69ce0e40d8a2e145bcc41`.
The source is an external artefact (not committed); the line numbers below
refer to that exact unpacked file.  The repository's prior matrix and O4 note
remain the committed comparison records.

## Assumption and theorem text

* `Preprint2027.tex:152--155` (Assumption `as:reg`) requires
  `c : R^n -> R^m` in `C^2`, a continuous strictly positive prior density in
  a neighbourhood of `M = c⁻¹(0)`, and full row rank `m` of `Dc(x)` at every
  `x in M`.  It presents one `C^2` embedded manifold of dimension `n-m`.
* `:164--167` (Theorem `thm:coarea`) claims weak convergence of the
  residual-noise posterior to the Hausdorff law with density
  `pi * ell * det(Dc Dcᵀ)^(-1/2)`, with the proof described as coarea plus an
  approximate identity.
* The displayed theorem has no countable-strata atlas, variable-rank
  allocation/trace, cross-stratum incidence bound, or intrinsic `G_q`
  tightness condition.  This confirms the matrix's statement-level
  non-subsumption observation.

## Appendix proof obligations actually present

* `:388` says the appendix assumes `as:reg`, absorbs a bounded continuous
  likelihood into the prior, and suppresses it.
* `:390--395` invokes Federer's coarea formula for an integrable `f` and says
  full rank on `M` is full rank “hence on a neighborhood”.  This is a local
  implicit-function statement; it does not itself provide one global tubular
  neighbourhood or uniform reach on a noncompact fibre.
* `:397--408` defines fibre integrals `F_phi(z)` and asserts continuity at
  `z=0` from the implicit function theorem, then applies dominated
  convergence, citing only “boundedness of `phi` and local integrability of
  `F`”.  No separate global integrability/tail, properness, finite-Hausdorff
  mass, uniform chart, or domination hypothesis is displayed here.
* `:410--416` proves the Euclidean-tube comparison using a nearest-point
  projection and a Weyl tube expansion, explicitly requiring epsilon below
  the reach.  No global/noncompact reach or countable allocation result is
  supplied.
* `:421--426` adds `Z_gamma < infinity` as “Gaussian-type tails” inside the
  variational paragraph; this is not part of `as:reg` and is not developed as
  an intrinsic near-level-set tail condition for the coarea theorem.

## What is verified, and what is not

| Question | Evidence-based result |
|---|---|
| Does Xu state/prove the regular full-row-rank coarea/Fixman limit? | **Yes, source-anchored** at theorem and Appendix lines above. The repository may safely cite it as the regular comparator. |
| Does the displayed theorem/appendix state P1's countable nonproper, variable-codimension posterior law? | **No.** No such atlas, allocation, or `G_q` condition occurs in the inspected source. |
| Does the appendix expose an additional global localization hypothesis that already equals P1? | **No explicit one found.** It uses “local integrability of F”, reach, and a Gaussian-tail sentence in a separate proposition, but no P1-equivalent condition. |
| Can absence of a displayed hypothesis prove the proof is invalid? | **No.** The source may rely on conventions or omitted standard assumptions; this audit records the boundary without declaring an error. |
| Is G1-1 complete? | **No.** The source check resolves the appendix reading task, but the full G1 gate also needs an explicit implication/non-equivalence witness for `G_q` versus any comparator hypothesis. |

## Implication decision

Keep Xu et al. as a **regular full-row-rank baseline**.  P1 can claim an
extension only conditionally on proving its own variable-codimension,
countable-strata posterior law, physical allocation/trace, and derived
intrinsic tightness.  The current project has not proved that complete target,
so this audit does not promote G1 or the P1 novelty claim.  If later work
finds a global assumption in a revised Xu version that entails those items,
the comparator row must be reclassified and P1 narrowed or retired.
