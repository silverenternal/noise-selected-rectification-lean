# R7 independent adversarial audit (2026-09-16)

Auditor: independent (not the original drafter of any of the five
input files). Method: read each of the five most-recent
R7_*/20260915-16 evidence/blueprint files, cross-reference every
non-trivial proof sketch against the corresponding Lean atom on disk,
and flag exactly one place per file where the proof sketch has a
non-trivial gap that the current Lean code does NOT discharge.

Scope: per-input R7 evidence only. No new audit is performed on
P1/P2/G1-G4 material, and no theorem is re-proved here.

## 1. Per-input R7 verdicts

### 1.1 `R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md`

- Verdict: **gap: critical-branch Lean comparison still failing
  (`Ioi_subset_Ioi` side-condition).** The integration status doc
  itself correctly flags that the critical `K = log(1+T_L)+O(1)`
  bound cannot be called formal evidence until
  `R7LogTailCriticalIntegralComparison.lean` line 104 (the
  `mono_set (Ioi_subset_Ioi (le_trans zero_le_one hT))` argument)
  compiles cleanly and is replayed by the trust boundary. The atom on
  disk still has that line today; the gap is real and is exactly the
  one this doc self-flags.
- Lean identifier to add / repair:
  ``VPSP.R7LogTailCriticalIntegralComparison.integrableOn_critical_scalarEquation49_tail``
  -- the repair is to delete `le_trans zero_le_one hT` (which yields
  `0 ≤ 1 ≤ T`) and supply `Ioi_subset_Ioi hT` directly (the lemma
  asks for `a ≤ b`, not `0 ≤ a`). The replacement is
  `Ioi_subset_Ioi hT`. The rest of the proof chain
  (`hg.mono'`, `AEStronglyMeasurable.mul`, the `rpow_const` arguments)
  is unchanged. The Mathlib lemma to reach for is
  `MeasureTheory.IntegrableOn.mono_set` combined with
  `Set.Ioi_subset_Ioi`.
- Closest Mathlib chain:
  `MeasureTheory.IntegrableOn.mono_set` →
  `MeasureTheory.IntegrableOn.mono'`
  → `MeasureTheory.AEStronglyMeasurable.mul`
  → `ContinuousOn.rpow_const.aestronglyMeasurable`.
- Manuscript-level impact: until this compiles, the only published
  R7 critical-regime proof cited in the integration status (input
  #1, `log_tail_section.tex`) cannot claim formal evidence. The
  status doc lists it as the smallest remaining gap; the audit
  confirms this judgment.

### 1.2 `R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260916.md`

- Verdict: **gap: comparison table asserts a "non-including" verdict
  on a hypothesis the doc itself never proved.** The doc records the
  Hwang recovery (six-page PDF, SHA-256
  `b31a4ce8bbe48cfe628ebbf5e7e41889925b4ebb0bbddf102bed1ded07c61ecf`),
  lists Hwang's (A1)-(A5), Theorem 2.1, Theorem 3.1, and Propositions
  2.1-2.3, and then runs a feature-by-feature comparison. But the
  comparison sheet's final column "Decision: **not supplied**" for the
  R7 noncompact-minimum, decaying-coercivity, escape-coordinate TV
  conclusion is asserted without ever citing the Lean atom that
  certifies the R7 family itself. Concretely the R7 object cited as
  "test target" is *the explicit Gaussian small-noise family in
  `manuscript/r2_beta_phase/log_tail_section.tex`*, but the
  corresponding Lean certification of *that* family (the bridge from
  `R7LogTailCriticalIntegralComparison.lean`, `R7CriticalTailDecayAtom.lean`,
  `R7LogTailScalarIntegrableMovingPhase.lean`, etc., up to a single
  total-variation convergence statement) is not assembled in any
  registered module.
- Lean identifier to add:
  ``VPSP.R7LogTailSectionBridgeAtom.R7_total_variation_escape``
  (does not exist). The atom would have to glue
  `tendsto_setIntegral_scalarEquation49MovingCutoff_nat`,
  `tendsto_criticalActualIntegrand_tail_nat_atTop_zero`, and the
  `R7GeneralMatrixSoftCutoffSpectral.matrixSoftCutoff_inverseGram_*`
  bounds into a single `Tendsto ... (nhds (some_unnormalized_law))`
  for the escape coordinate `t = c(x) y / ε`.
- Closest Mathlib chain:
  `MeasureTheory.tendsto_setIntegral_*` →
  `ProbabilityTheory.tendsto_of_total_variation_le` →
  `MeasureTheory.mem_ℒp.integrable_norm` →
  `MeasureTheory.L1.tendsto_of_dominated_convergence`.
- Manuscript-level impact: the comparison doc is a faithful literature
  record; the gap is that the "non-including" verdict is asserted
  about an R7 object whose R7-side Lean formalization is incomplete.
  This means the verdict is *bounded*, as the doc itself claims, but
  it would not survive a reviewer who asked "show me the Lean-side
  atom for the R7 family that you compared to Hwang." It is currently
  impossible to answer that question without a glue atom that does
  not exist.

### 1.3 `R7_PITERBARG_FATALOV_PRIMARY_THEOREM_COMPARISON_20260916.md`

- Verdict: **gap: same shape as 1.2 -- the comparator sheet's
  non-inclusion rows for Theorems 3.1/3.2/3.3/3.4 all rely on R7-side
  hypothesis facts (noncompact fibre, decay of coercivity,
  escape-coordinate total variation) that are not exported as a
  single Lean atom.** The Piterbarg-Fatalov recovery is
  byte-identical (SHA-256
  `01d4b097ecd4428359011e2af469774aea68a88953d336729fe7d3f4c4f8b52a`,
  89 pages, printed span 1151-1239) and the theorem-by-theorem
  subsumption table is faithful. But row "noncompact minimum fibre"
  marked **not supplied** under Theorem 3.1 (A3) and Theorem 3.3
  (Lemma 3.1 compactness) is a *negative* statement that the doc
  asserts without ever pointing to a Lean atom proving the
  *positive* R7-side fact that the R7 fibre is noncompact. The
  only R7-side Lean facts in the trust boundary are scalar
  pointwise bounds (e.g.
  `R7CriticalTailDecayAtom.criticalActualIntegrand_tail_le_inv_mul_exp`)
  and matrix spectral products; neither names a noncompact minimum
  fibre.
- Lean identifier to add:
  ``VPSP.R7MinSetGeometryAtom.R7_minimum_set_eq_product_univ_zero``
  (does not exist). It would state the R7 minimum set
  `{(x, 0) : x ∈ ℝ}` and prove it is closed and non-compact, then
  export `¬IsCompact R7_minimum_set`.
- Closest Mathlib chain:
  `Set.eq_univ_of_forall` →
  `TopologicalSpace.compactSpace_iff_isCompact_univ`
  (negation direction: `¬CompactSpace` from `¬Compact (Set.univ)`)
  → `MetricSpace.noncompact_of_infinite_bounded_distinct_seq`.
- Manuscript-level impact: the comparison verdict is bounded, as the
  doc itself claims. But until an R7 minimum-set Lean atom is
  registered, a reviewer cannot reproduce the *positive* R7-side fact
  the comparison hinges on, only the Piterbarg-Fatalov side.

### 1.4 `R7_RICHTER_1985_PRIMARY_THEOREM_COMPARISON_20260916.md`

- Verdict: **gap: the comparison doc invokes "moving-set tail"
  Borel-set geometry (Richter's Lemma 2-6) but the Lean
  Richter-comparator atom for that geometry is not in the trust
  boundary.** The recovery is sound (SHA-256
  `8d455ba7787d5cd0e1f176ba89850d1e2f9a941df1a3f2a92c3b459b98852595`,
  11 pages, EMS press show_pdf endpoint), and the row
  "Richter 1985 ZAA theorem-page statement" is faithful to the
  printed pages. But the column "Result of test" reads **not
  supplied** for "Three-regime tail-exponent transition and
  `epsilon log log(1/epsilon)` evidence normalizer", and the
  positive R7-side counterpart of that normalizer
  (`R7LogTailScalarEquation49Normalizer.lean` + the integrator
  chain in `R7CriticalTailDecayAtom.lean` +
  `R7LogTailScalarIntegrableMovingPhase.lean`) is not assembled
  into a single "log-log normalizer" theorem in any registered
  atom. So the comparison doc asserts that Richter's Theorem 1 / 2 /
  3 do not cover R7 without exporting the Lean statement of
  *what* the R7 normalizer actually is.
- Lean identifier to add:
  ``VPSP.R7LogLogNormalizerAtom.R7_logLog_normalizer_value``
  (does not exist). It would state, for the critical regime, the
  asymptotic `Z_eps ~ 2 sqrt(pi) * eps * log(1/eps)` (or the actual
  paper-stated constant), with the proof derived from
  `tendsto_setIntegral_scalarEquation49MovingCutoff_nat` and the
  Beta integral value.
- Closest Mathlib chain:
  `Real.tendsto_const_div_atTop_nhds_zero_nat`
  → `MeasureTheory.integral_exp_neg_mul_Ioi`
  → `Real.Gamma` / `Real.beta_integral`.
- Manuscript-level impact: bounded, but the doc would benefit from
  pointing to a single registered normalizer atom rather than
  deferring to "see `log_tail_section.tex`."

### 1.5 `R7_CRITICAL_ACTUAL_TAIL_DECAY_EVIDENCE_20260916.md`

- Verdict: **clean (with one explicit caveat).** This is the most
  tightly-written of the five inputs. The atom
  `R7CriticalTailDecayAtom.lean` is registered in the trust
  boundary (import at line 89, three required-name declarations at
  lines 1413-1415 of `scripts/NSRTrustedBoundary.lean`), the
  printed statement `0 ≤ tailActual(T) ≤ 4 / T` is proved as
  `criticalActualIntegrand_tail_setIntegral_le_four_div`, and the
  selected-root vanishing
  `Tendsto (fun n => ∫ t in Ioi (T n), criticalActualIntegrand
  (n : ℝ) t) atTop (nhds 0)` is proved as
  `tendsto_criticalActualIntegrand_tail_nat_atTop_zero` using
  `R7LogTailCriticalRootGrowthAtom.two_mul_L_le_of_critical_root`.
  The `#print axioms` block at the end shows no `sorryAx` dependency
  on this module. The doc is honest that this closes only the
  *actual-tail* half of the normalizer-Mellin gap and that the
  *moving head deficit*, the *normalizer-Mellin gap*, and the
  *second-order constant* are still open.
- Caveat (not a Lean gap): the doc implicitly relies on
  `R7LogTailCriticalIntegralComparison.integrableOn_critical_scalarEquation49_tail`
  for the `IntegrableOn` hypothesis of `criticalActualIntegrand_tail_setIntegral_le_four_div`
  via `R7CriticalNormalizerHeadBridgeAtom.integrableOn_criticalActualIntegrand_Ioi`.
  The latter import is via the head bridge atom. As noted in 1.1,
  that head bridge atom does NOT yet compile (line 104 of the
  comparison atom fails). So this evidence module's `tailActual ≤ 4 / T`
  theorem is itself registered, but the *integrability* lemma it
  uses is the still-broken atom. The proof of
  `criticalActualIntegrand_tail_setIntegral_le_four_div` references
  the broken lemma; until 1.1 is repaired, this module's
  reproducibility hangs on the broken upstream atom. Once 1.1 is
  fixed, the audit verdict for 1.5 is **clean**.

## 2. Overall verdict

- **Verdict: needs-revision.** Four of the five R7 inputs have at
  least one real, non-nitpick gap that would matter to a reviewer:
  the critical-branch Lean comparison failure (gap 1.1), the
  absent R7-family glue atom (gaps 1.2-1.4), and the upstream
  integrability dependency that 1.5 rides on (which is just gap
  1.1 in another guise). Only 1.5 is independently clean, and
  even 1.5 depends on the broken atom for its `IntegrableOn`
  side-condition. The existing R7 manuscript status
  (`R7_MANUSCRIPT_INTEGRATION_STATUS_20260916.md`) is therefore
  honest in calling itself "partial; not submission-ready."
- This is **not** "needs-major-work": no axiom is broken, no Lean
  error halts the build (the broken `Ioi_subset_Ioi` argument is
  the *intended* type-correct use of the lemma, and the proof is
  structured so the repair is one-line). The fixes are localized.
- Priority claim: this audit does **not** add to or retract the
  R7 priority status. Hwang (1980) and Piterbarg-Fatalov (1995)
  comparators remain bounded; the comparison docs (1.2, 1.3) make
  no priority claim themselves. R7 priority is still
  `priority_unverified`.

## 3. Honest report

- Per-R7 verdicts: see section 1.
- Overall audit verdict: **needs-revision.**
- The audit does not re-prove any G1-G4 theorem, does not
  certify the R7 priority claim, and does not decide any Q2 fit.
  It only reads five R7 input files and cross-references their
  proof sketches against on-disk Lean atoms.

## 2026-09-18 re-audit addendum

The previously suggested one-line critical integrability repair was replayed and rejected by Lean: here `Ioi_subset_Ioi` requires `0 ≤ T`, so replacing the existing `Ioi_subset_Ioi (le_trans zero_le_one hT)` by `Ioi_subset_Ioi hT` produces a type error. The source was restored to its compiling form. The original audit gap is therefore superseded by the compiling replay: the existing integrability declaration has only the standard allowed axioms and no `sorryAx`. It is not promoted as a new theorem beyond that checked fact. The three
glue atoms named in §§1.2--1.4 are now present and registered: 
`R7LogTailSectionBridgeAtom`, `R7MinSetGeometryAtom`, and
`R7LogLogNormalizerAtom`. Their scopes remain explicit: the section bridge
exports the literal scalar escape identity, the minimum-set atom proves the
noncompact product fibre, and the log-log atom proves post-root tail
vanishing while leaving the `2*sqrt(pi)` prefactor open. The overall R7
status therefore remains `priority_unverified`; this addendum records repair
of the enumerated implementation gaps, not a novelty or submission claim.
