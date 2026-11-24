# Independent mathematical audit: second-stage periodic manuscript (2026-09-27)

Scope: `manuscript/second_stage_periodic/{main,profile_class_core,periodic_core}.tex` against the named Lean declarations. This is a theorem-and-proof audit, not a historical priority or journal audit. No QTDS, JMAA resubmission, R4, or R7 result is counted here.

## Verified theorem crosswalk

| Paper claim | Direct evidence | Audit |
| --- | --- | --- |
| The stated profile hypotheses are precisely the class fields | `profile_class_core.tex:7-18`; `P1PeriodicCleanFibreClass.lean:37-51` | Match: pointwise period, `ContDiff ℝ 3`, finite nonempty roots in `[0,P)`, complete catalogue, positive uniform derivative bound. No posterior or atlas certificate is a field. |
| Full physical evidence has positive two-term coefficients | `profile_class_core.tex:96-110,192-205`; `N2ProfileClassTwoTermPositivity20260927.lean:25-110` | Match: theorem has no extra class hypotheses. It states the normalized full evidence remainder divided by `ε²` tends to zero, with both coefficients positive. |
| One radius supports root-union and every fixed-box rare rate | `profile_class_core.tex:207-250`; `N2ProfileClassSingleRootRarePosterior20260927.lean:126-179` | Match: one existential radius binds the union rate and all labels. This concerns literal physical boxes. |
| Conditional root-union atomic BL law and label `ℓ¹` law share a radius | `profile_class_core.tex:252-304`; `N3ProfileRootLabelTotalVariation20260927.lean:187-210` | Match: joint theorem uses one existential `ρ`; `N3ProfileRootUnionConditionalAtomicLaw20260927.lean:269-315,357-468` supplies weighted countable exchange and normalized atomic weights. The label sum is `∑ |pε,i-ai/A|→0`; standard probabilistic total variation is half this sum. |
| Whole-plane sheet posterior limit | `profile_class_core.tex:306-349`; `N3ProfileClassPhysicalPosteriorBL20260927.lean:393-432,570-614` | Match for unit-bounded continuous tests, with explicit normalized density. The paper's every-bounded-continuous claim follows by elementary scalar rescaling, which is written in the prose proof. |
| Explicit sine, cubic perturbation and degenerate model | `periodic_core.tex:54-245,306-447` and the file crosswalk there | Mathematical estimates inspected: sheet moving-window quotient, Gaussian root majorant, cemetery comparison, and the `t⁴/ε²=t⁻²` degeneracy rate are consistent. |

## Resolved checks and remaining boundaries

1. **Positive-noise conditioning is now directly proved for the physical union.** `profile_class_core.tex:254-265` speaks of conditioning on `I_ρ` for every positive `ε`; the original limit module used totalized division and only needed eventual denominator positivity (`N3ProfileRootUnionConditionalAtomicLaw20260927.lean:329-332,412-428`). The new `N3ProfileRootUnionPositiveMass20260927.lean:24-64` proves `rootUnionPhysicalMass_pos`: for every `ρ>0` and `ε>0`, the true normalized Gaussian mass of the literal root-box union is positive. It exhibits a root-box point, proves the union is open and has positive Lebesgue measure, proves the physical density has full support, and applies the positive set-integral criterion. The module is registered in the shared build and passed the 10,451-job full replay and trusted-boundary check.
2. **Formal theorem states unit BL, paper states every bounded Lipschitz.** The joint Lean result at `N3ProfileRootLabelTotalVariation20260927.lean:187-210` takes `IsUnitBoundedLipschitz`; the manuscript's conditional-law proof now explicitly gives the scalar-rescaling argument, including constant tests. This resolves the exposition-to-formal-scope gap.
3. **Avoid conflating the two total variation spaces.** `profile_class_core.tex:266-275` correctly restricts `ℓ¹` convergence to the discrete root label. At every positive `ε`, the conditional physical posterior is absolutely continuous while the limit is atomic, so their physical-space total variation distance is maximal under the usual convention. Keep this explicit distinction in the abstract and any cover letter.
4. **Existential radii are sufficient but not literally a single theorem naming all paper conclusions.** The evidence theorem at `N2ProfileClassTwoTermPositivity20260927.lean:95-110` eliminates the radius from its conclusion; the joint conditional theorem constructs its own radius from the same `exists_common_root_box_radius` certificate. The proofs apply to any radius with that certificate, so the paper's same physical allocation claim is mathematically justified, but a single all-conclusions radius theorem would make the formal crosswalk immediate. Do not treat unrelated existential witnesses as equal merely because they are both named `ρ`.

No fatal mathematical contradiction was found in the originally inspected claims. The weighted first-variation theorem was added afterward and independently checked in the follow-up below. This audit does not certify historical priority or referee-level novelty. The general canonical selected-cell interface remains outside these theorems.

## Independent follow-up: weighted first variation and tangential signed correction

The new `profile_class_core.tex:360-440` was checked against `N3ProfileWeightedPhysicalTwoTerm20260927.lean`. Focused `lake env lean Research/NoiseSelectedRectification/N3ProfileWeightedPhysicalTwoTerm20260927.lean` exits 0; all three main declarations print only `propext`, `Classical.choice`, and `Quot.sound` as axioms. The `ring_nf` text in the command output is a tactic suggestion, not a proof failure.

| Check | Evidence | Finding |
| --- | --- | --- |
| Gaussian normalization | Lean `:31-44,122-162,193-207`; paper `:371-383` | `physicalWeightedNumerator` is `c₂∫ profileClassDensity·f`, with `c₂=(2π)⁻¹`; `N_f` uses the same constant. The root producer's normalized density is converted explicitly at `:149-160`. The sheet proof's identically named `profilePhysicalDensity` belongs to a different namespace and is unnormalized (`N2ProfileClassSheetSecondOrder20260927.lean:358-361`); its equality with `profileClassDensity` is correct. No missing or doubled constant. |
| Test assumptions | Lean `:196-207,255-271`; paper `:360-370` | Match for unit-bounded continuous `f`, continuous bounded normal derivative trace, pointwise normal differentiability at the sheet, and one global normal Lipschitz constant. Lean's `D≥0` follows from `|df(0)|≤D`. No tangential derivative is needed. |
| Same physical partition | Lean `:122-191,208-250`; paper `:392-407` | One geometric `ρ` is used for weighted root exchange and cemetery in the full numerator theorem; the fixed sheet strip is unchanged, and exact three-piece integral additivity is invoked at `:245-249`. |
| Coefficients and quotient | Lean `:36-44,196-207,255-296`; paper `:373-390` | `N_f=sheetWeightedCoefficient`, `B_f=rootWeightedCoefficient`, and Bayes normalization gives `B_f/L_g−A_gN_f/L_g²`. The sheet pointwise derivative has exactly the two odd terms `u³f(s,0)` and `u d(s)`. |
| Tangential correction | Lean `:298-327`; paper `:416-440` | For `f(s,y)=φ(s)`, the normal derivative and Lipschitz constant are zero. Scaling handles arbitrary bounded continuous `φ`. The signed coefficient measure is finite by summability/integrability and has total mass zero by `φ=1`. |

**Scope boundary:** Lean proves a testwise first-order limit for each unit-bounded continuous tangential observable. It does not construct a signed-measure object or prove total-variation-norm convergence of scaled tangential marginals. The paper says “tested on bounded continuous tangential observables,” which is accurate; keep that qualification. The representing finite signed measure is a valid mathematical identification of the coefficient functional, not a TV-convergence theorem. No fatal mismatch was found in the new weighted theorem or its corollary.

## 2026-09-27 current-state addendum: signed and ambient measure objects

The final **Scope boundary** sentence above is superseded. The current
`N3ProfileTangentialSignedTVObstruction20260927.lean` constructs the actual
signed first-correction measure, identifies its integral against every
bounded continuous tangential test with the true posterior's first variation,
and evaluates the scaled error on the complete root set. The separate
`N3ProfileTangentialVariationLower20260927.lean` proves the real full
variation mass is at least `A_g/L_g>0`; it is not a TV convergence claim.
`N3ProfileTangentialCorrectionMassZero20260927.lean` proves the signed
correction's whole-space mass is zero, matching the paper's normalization
sentence.

The new ambient proposition in `profile_class_core.tex` uses the same genuine
normalized posterior and the pushforward of the normalized sheet density.
`N3ProfileAmbientTVBoundary20260927.lean` proves that finite-noise measure
gives the sheet zero mass, the limit gives it mass one, their signed
difference has full variation mass exactly two, and the probability-TV
convention gives one. It also proves the unit bounded-Lipschitz convergence
for these exact measure objects. The paper's statement and proof use precisely
these objects and distinguish full variation from half-variation. The final
registered complete build and trusted-boundary replay passed, as recorded
in `05_execution_ledger.md`; no generic canonical selected-cell conclusion
is inferred from this profile-class proposition.

The subsequent conditional physical-TV proposition is likewise checked
against `N3ProfileRootConditionalTVBoundary20260927.lean`: the conditional
measure is formed from the **actual** normalized posterior on the same
literal root-box union and is a probability because that event has positive
mass; the atomic target uses the existing `a_i/A_g` weights. The line
`y=1` has respective masses zero and one, and the Lean Jordan theorem gives
full variation two / probability TV one. This does not contradict the
existing discrete root-label `ℓ¹` theorem, which lives on the label space.

## 2026-09-27 addendum: exact BL constant and uniform ambient Taylor class

The new exact tangential BL corollary is checked against
`N3ProfileTangentialExactBLAsymptotic20260927.lean`: its distance is the
supremum over exactly the tangential pullbacks in the paper's unit BL class,
its baseline is the actual normalized sheet coefficient, and its scaled
limit is the supremum norm of the root-minus-normalization correction.
`N3ProfileTangentialBLNormPositive20260927.lean` proves strict positivity
for every profile via `min (infDist(s, rootSet)) 1`. The root set is closed,
countable and proper; this test kills the root coefficient but has strictly
positive sheet expectation. The paper claims no numeric lower bound uniform
over the profile class and no TV first derivative.

The new ambient common-Taylor proposition is checked against
`N3ProfileAmbientUniformPosteriorFirstVariation20260927.lean`. Its exact
class is ambient unit BL `f` with a continuous normal trace `df`,
`|df|≤1`, and one **shared** `K≥0` satisfying
`|f(s,y)-f(s,0)-y df(s)|≤K y²` globally. The Lean theorem proves the
uniform epsilon-delta form over this whole class for the literal full-plane
posterior and the same `N_f`, `B_f`, `L_g`, `A_g` coefficients in the paper.
Its imported `N3ProfileUniformAmbientWeightedSheetVariation20260927.lean`
controls the actual moving sheet uniformly by an L¹ kernel error and the
integrable `|u|Q`, `Q` moments. The already proved root-box and cemetery
uniform estimates, followed by the uniform normalization algebra, close the
whole-posterior quantifiers. This is stronger than a testwise ambient C¹
limit but does **not** assert uniformity over all ambient unit BL tests
without a common normal Taylor modulus. The paper's supremum-limit display
follows from the Lean uniform epsilon-delta theorem; the class contains
the zero test, so its supremum is well defined and nonnegative.

The adjoining obstruction proposition is checked against
`N3ProfileAmbientC1NoCommonModulusObstruction20260927.lean`. For each
profile, the smooth family `fε(s,y)=ε(1−cos(y/ε))/2` is unit BL for small
positive ε and has zero normal derivative on the sheet. Its sheet
coefficient is zero and its root coefficient tends to zero. The formalized
dominated-convergence sheet moment has a strictly positive limit; the
nonnegative full numerator dominates that physical sheet contribution,
and full evidence divided by ε tends to `L_g>0`. The final Lean theorem
negates exactly a uniform epsilon-delta first variation over all ambient
unit BL tests with pointwise normal derivatives. It does not contradict
the preceding fixed-test theorem or the common-Taylor uniform theorem.

The refreshed paper PDF is 18 pages, built by two `pdflatex` passes with
no warnings and visually checked at the new propositions. These checks
are theorem-scope and typesetting checks, not historical priority,
journal-tier, or generic NSR-S submission certification.
