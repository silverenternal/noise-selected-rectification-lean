# R7 manuscript claim ledger

Status: **archived preceding-stage manuscript claim inventory, last
reconciled on 2026-09-15; excluded from active second-stage N1/G2 completion,
innovation, and readiness counts.**
This is a pre-submission control record for
`manuscript/r2_beta_phase/log_tail_main.tex`.  It separates conventional
proof status from literature status.  A passed proof audit means only that
the displayed exact-family claim has been checked; every claim below remains
`priority_unverified` until a sufficient theorem-level primary-source screen
is completed.

## Compiled object and governing scope

The object active within that archived R7 workstream was
`log_tail_main.tex`, which inputs exactly these thirteen components:

1. `log_tail_section.tex`;
2. `log_tail_supercritical_microscopic_extension.tex`;
3. `log_tail_bounded_coefficient_stability_extension.tex`;
4. `log_tail_critical_asymmetric_tails_extension.tex`.
5. `log_tail_logpower_critical_phase_extension.tex`;
6. `log_tail_logpower_asymmetric_coefficient_extension.tex`; and
7. `log_tail_coefficient_oscillation_boundary_extension.tex`; and
8. `log_tail_two_sided_sign_ratio_criterion_extension.tex`.
9. `log_tail_codimension_two_escape_extension.tex`.
10. `log_tail_anisotropic_fixed_codimension_extension.tex`.
11. `log_tail_fixed_codimension_polynomial_phase_extension.tex`.
12. `log_tail_fixed_matrix_polynomial_phase_extension.tex`.
13. `log_tail_branch_fixed_matrix_polynomial_phase_extension.tex`.

It concerns the displayed independent standard Gaussian two-dimensional
product models and one exact fixed-finite-codimension Gaussian family, with a
fixed noise parameter `epsilon -> 0`. It does not prove a theorem for
arbitrary noncompact fibres, dimensions varying with the noise, arbitrary
logarithmic tails, NSR-S posteriors, or unscaled limits.

The build replay performed for this ledger ran twice from
`manuscript/r2_beta_phase`:

```sh
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
pdflatex -interaction=nonstopmode -halt-on-error log_tail_main.tex
rg -n 'undefined|LaTeX Warning|Citation|Reference|Error|Overfull|Underfull' \
  log_tail_main.log
```

`R7_BILODEAU_PRIMARY_COMPARISON_MANUSCRIPT_REPLAY_20260914.md` is the
historical eleven-page, eight-input integration replay. The later twelve-page
source is independently replayed after the Richter, Bras, Fatalov,
and Freire--Vargas integrations in
`R7_RICHTER_1985_POST_INTEGRATION_INDEPENDENT_AUDIT_20260914.md`,
`R7_BRAS_2022_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`,
`R7_FATALOV_2017_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`, and
`R7_FREIRE_VARGAS_2018_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`.
These replays validate source reproducibility and bounded comparison wording,
not mathematical priority.

The current two-sided sign-ratio integration is independently rechecked in
`R7_TWO_SIDED_SIGN_RATIO_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`.
It builds the then-current eight-input source in isolation, checks Proposition 8's
page rendering, and confirms that the Drasin record is scalar context only.
It adds no priority, Q2, or submission conclusion.

## Claim-by-claim ledger

| current claim | exact assumptions | proof and independent-audit evidence | source-comparison status | usable manuscript wording | prohibited wording |
| --- | --- | --- | --- | --- | --- |
| **Three-regime exact classification** (Theorem `thm:log-tail`) | `X,Y` independent standard Gaussians; fixed `alpha in R`; `F_alpha(x,y)=exp(-x^2/2)(1+x^2)^alpha y`; Gaussian-product tilt by `exp(-F_alpha^2/(2 epsilon^2))`. The three branches have respectively `alpha>1/2`, `alpha=1/2`, and `alpha<1/2`; each uses its displayed `T_L` normalization. | Proof: `manuscript/r2_beta_phase/log_tail_section.tex`. Conventional proof repair: `R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`. Independent current audit: `R7_LOG_TAIL_MANUSCRIPT_PROOF_AUDIT_20260914.md`. | Maslov--Fedoryuk, Chebotarev, Watanabe 2001, Ievlev, normalized-Laplace, Bras 2022, Hwang 1980, Leger--Vialard 2023, Piterbarg--Fatalov 1995, and Richter 1985 have theorem-level non-inclusion only at their displayed scopes. The Leger--Vialard primary and independent audits are `R7_GEOMETRIC_LAPLACE_PRIMARY_COMPARATOR_AUDIT_20260915.md` and `R7_GEOMETRIC_LAPLACE_INDEPENDENT_AUDIT_20260915.md`. The Bras record and independent audit are `R7_BRAS_2022_DEGENERATE_GIBBS_PRIMARY_COMPARATOR_20260915.md` and `R7_BRAS_2022_DEGENERATE_GIBBS_INDEPENDENT_AUDIT_20260915.md`; the remaining bounded comparisons and Richter integration replay are listed in `R7_LOG_TAIL_PRIMARY_TEXT_RECOVERY_20260914.md`, `R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`, `R7_DIRECT_NONCOMPACT_LOGTAIL_COMPARATOR_20260914.md`, `R7_NONCOMPACT_NORMALIZED_LAPLACE_COMPARATOR_20260914.md`, `R7_MINIMUM_AT_INFINITY_PRIMARY_SCREEN_20260914.md`, `R7_HWANG_1980_PRIMARY_THEOREM_COMPARISON_20260914.md`, `R7_PITERBARG_FATALOV_MATHNET_PRIMARY_THEOREM_COMPARISON_20260914.md`, `R7_RICHTER_1985_ESCAPE_TO_INFINITY_GAUSSIAN_PRIMARY_COMPARATOR_20260914.md`, and `R7_RICHTER_1985_POST_INTEGRATION_INDEPENDENT_AUDIT_20260914.md`. Fatalov 2017 is independently audited and manuscript-integrated under the later comparator update. Priority is unverified. | “For this explicit Gaussian family, we prove the following three-regime evidence and total-variation classification.” | “the first noncompact Laplace trichotomy”; “a general noncompact-fibre theorem”; “a new Laplace asymptotic”; “submission-ready result”. |
| **Supercritical microscopic normal law** (Proposition `prop:log-tail-microscopic`) | Assumptions of the exact family above plus fixed `alpha>1/2`; coordinate is `(X,F_alpha(X,Y)/epsilon)`. | Proof: `log_tail_supercritical_microscopic_extension.tex`. Atom: `R7_LOG_TAIL_SUPERCRITICAL_MICROSCOPIC_TV_20260914.md`. Independent audits: `R7_LOG_TAIL_SUPERCRITICAL_MICROSCOPIC_TV_AUDIT_20260914.md` and the supercritical section of `R7_EXPANDED_MANUSCRIPT_PROOF_AUDIT_20260914.md`. | No theorem-level source comparison was completed specifically for this rescaled joint-TV conclusion. General R7 comparisons above do not establish its novelty. Status `priority_unverified`. | “The explicit supercritical model also admits the following joint-TV limit in its adaptive normal coordinate.” | “the first microscopic normal law”; “a general transverse Gaussian limit”; “a posterior Bernstein--von Mises theorem”. |
| **Bounded positive normal-coefficient stability** (Proposition `prop:bounded-coefficient`) | Fixed `alpha>1/2`; Borel `c:R -> (0,infinity)` with constants `0<c_-<=c(x)<=c_+<infinity`; `F_(alpha,c)=exp(-x^2/2)(1+x^2)^alpha c(x)y`. | Proof: `log_tail_bounded_coefficient_stability_extension.tex`. Atom: `R7_BOUNDED_NORMAL_COEFFICIENT_STABILITY_20260914.md`. Independent audit: `R7_BOUNDED_NORMAL_COEFFICIENT_STABILITY_AUDIT_20260914.md` and bounded-coefficient section of `R7_EXPANDED_MANUSCRIPT_PROOF_AUDIT_20260914.md`. | Two primary theorem texts were checked non-including at their stated scope in `R7_BOUNDED_COEFFICIENT_COMPARATOR_20260914.md`. This finite screen does not determine priority. | “Within the fixed supercritical Gaussian product family, bounded positive Borel normal coefficients reweight the tangential limit by `1/c`.” | “stability under arbitrary perturbations”; “robust noncompact-fibre Laplace theorem”; “first Borel-coefficient result”. |
| **Critical asymmetric-tail stability** (Proposition `prop:critical-asymmetric`) | Critical base exponent exactly `alpha=1/2`; Borel `c` with `0<c_0<=c<=c_1<infinity`; one-sided positive limits `c(x)->c_+` at `+infinity` and `c(x)->c_-` at `-infinity`; use `A_L=log(1+T_L)` from the base critical theorem. | Proof: `log_tail_critical_asymmetric_tails_extension.tex`. Atom: `R7_CRITICAL_ASYMMETRIC_TAILS_20260914.md`. Independent audit: `R7_CRITICAL_ASYMMETRIC_TAILS_AUDIT_20260914.md`. Standalone typesetting replay: `R7_CRITICAL_ASYMMETRIC_TAILS_BUILD_REPLAY_20260914.md`. | No dedicated theorem-level comparator has yet been completed for the asymmetric-tail conclusion. The existing R7 source records only establish non-inclusion for particular inspected theorems. Status `priority_unverified`. | “For the stated bounded Borel coefficient model with positive one-sided tail limits, the limit sign weights are proportional to the reciprocal tail coefficients.” | “a universal critical sign-bias law”; “the first asymmetric escape theorem”; “a general result for noncompact zero fibres”. |
| **Log-power phase and asymmetric-coefficient classification** (Proposition 6) | Fixed `eta in R`; `F_(eta,c)=exp(-x^2/2)sqrt(1+x^2)[log(e+x^2)]^eta c(x)y`; Borel `c` satisfies positive global upper/lower bounds and positive one-sided limits. | Proof: `log_tail_logpower_asymmetric_coefficient_extension.tex`. Blueprint/evidence/audit: `R7_LOGPOWER_ASYMMETRIC_COEFFICIENT_{BLUEPRINT,EVIDENCE,AUDIT}_20260914.md`. | No dedicated theorem-level source comparison is complete. Existing R7 comparisons are limited to their inspected scopes. Status `priority_unverified`. | “For the stated log-power Gaussian family, reciprocal tail coefficients determine the escaped sign weights, while the integrable phase has the displayed reciprocal-coefficient law.” | “a general slowly varying theorem”; “the first asymmetric log-power law”; “a general noncompact-fibre result”. |
| **Bounded oscillation sharp boundary** | Fixed `eta<=1`; one fixed Borel `c in [1,2]`, equal to one on the negative side and alternating in `H_eta(x^2)` blocks on the positive side. | Proof: `log_tail_coefficient_oscillation_boundary_extension.tex`. Conventional evidence and independent audit: `R7_ESCAPE_COEFFICIENT_OSCILLATION_{EVIDENCE,INDEPENDENT_AUDIT}_20260914.md`. | The Drasin comparison identifies classical scalar slow-variation context only; no priority conclusion is available. | “For the displayed fixed coefficient, the sign marginal has incompatible `1/2` and `1/3` subsequential limits.” | “tail limits are necessary”; “a general oscillation theorem”; “a first sharp noncompact law”. |
| **Two-sided reciprocal cumulative-mass sign criterion** | Fixed `eta<=1`; on each sign, `c(x)=a_s(H_eta(x^2))` for Borel `a_s` with common fixed bounds `0<c0<=a_s<=c1`. | Proof: `log_tail_two_sided_sign_ratio_criterion_extension.tex`. Conventional evidence and independent audit: `R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_{EVIDENCE,INDEPENDENT_AUDIT}_20260914.md`. | Hult--Lindskog 2006 gives a closer normalized fixed-tail-measure regular-variation context, while Drasin gives scalar Tauberian context; neither theorem states two arbitrary branch masses, the Gaussian likelihood, or the sign iff. `R7_TWO_SIDED_SIGN_RATIO_PRIMARY_COMPARISON_20260915.md`, `R7_HULT_LINDSKOG_2006_TAIL_MEASURE_COMPARATOR_INDEPENDENT_AUDIT_20260915.md`, and the current-text audit `R7_HULT_LINDSKOG_2006_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md` bound the checked theorem scope. This finite comparison does not decide priority. | “In the displayed two-sided family, sign convergence is equivalent to convergence of the ratio of reciprocal cumulative masses.” | “a joint-TV criterion”; “a necessary condition for every coefficient”; “a general slow-variation theorem”; “first”. |
| **Fixed-codimension cumulative-coordinate escape law** | Fixed integer `d>=1`; independent standard Gaussian `X in R`, `Y in R^d`; Borel `b_\pm:[0,infinity)->[c0,c1]`; `F_(d,b)=exp(-X^2/(2d))b_(sgn X)(|X|)Y`; the escape coordinate is clipped branchwise cumulative `b_s^(-d)` mass and the residual coordinate is `F_(d,b)/epsilon`. The former codimension-two family is the `d=2` member. | Proof: `log_tail_codimension_two_escape_extension.tex`. Conventional and independent audits: `R7_FIXED_ARBITRARY_CODIMENSION_CRITICAL_GAUSSIAN_ESCAPE_EVIDENCE_20260915.md` and `R7_FIXED_ARBITRARY_CODIMENSION_CRITICAL_GAUSSIAN_ESCAPE_INDEPENDENT_AUDIT_20260915.md`; current-source post-integration audit and isolated replay: `R7_FIXED_ARBITRARY_CODIMENSION_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`. | Hwang, Bolthausen, and Hult--Lindskog retain bounded non-inclusion records at their displayed scopes, transferred from the checked codimension-two member and not exhaustive. | “For every stated fixed normal dimension, the displayed Gaussian family has the stated normalizer, cumulative escape coordinate, and residual-coordinate joint-TV limit.” | “a result for dimensions varying with noise”; “first”; “submission-ready”. |
| **Anisotropic fixed-codimension escape and joint law** | Fixed integer `d>=1`; Borel `A_\pm:[0,infinity)->GL_d(R)` with uniform singular bounds `a0|v|<=|A_s(t)v|<=a1|v|`; `F=e^(-x^2/(2d))A_(sgn x)(|x|)y`; the coordinate is clipped branchwise `|det A_s|^(-1)` cumulative mass and the residual is `F/epsilon`. | Proof: `log_tail_anisotropic_fixed_codimension_extension.tex`; pre-integration derivation/audit: `R7_FIXED_CODIMENSION_ANISOTROPIC_NORMAL_EXTENSION_{BLUEPRINT,INDEPENDENT_AUDIT}_20260915.md`; current source replay: `R7_ANISOTROPIC_FIXED_CODIMENSION_JOINT_TV_INTEGRATION_REPLAY_20260915.md`; assembled-source mathematical, scope-language, and isolated-build audit: `R7_ASSEMBLED_EIGHTEEN_PAGE_INDEPENDENT_AUDIT_20260915.md`. | No dedicated direct-source comparison; status `priority_unverified`. | “For the stated fixed-dimensional matrix family, determinant-weighted cumulative masses give the displayed normalizer, sign law, cumulative escape coordinate, and residual-coordinate joint-TV limit.” | “a result for dimensions varying with noise”; “a general noncompact-fibre theorem”; “first”; “submission-ready”. |
| **Fixed-codimension polynomial normal-coefficient phase law** (Theorem `thm:fixed-codimension-polynomial-phase`) | Fixed integer `d>=1`, fixed `beta in R`, independent standard Gaussian `X in R`, `Y in R^d`; `F_(d,beta)=exp(-X^2/(2d))(1+X^2)^beta Y`; normalized Gaussian-product tilt. With `q=d beta`, the three regimes are `q>1/2`, `q=1/2`, and `q<1/2`; the latter two use the unique root `T_L` and the stated escape coordinates. | Conventional proof: `log_tail_fixed_codimension_polynomial_phase_extension.tex`. Exact reduction/root/normalizer evidence: `R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_NORMALIZER_EVIDENCE_20260915.md`. Independent transformed-density/TV audit: `R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_JOINT_TV_AUDIT_20260915.md`. Current-source audit and replay: `R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_POST_INTEGRATION_AUDIT_20260915.md` and `R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_MANUSCRIPT_REPLAY_20260915.md`. Lean checks threshold algebra only in `R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_LEAN_ATOMS_20260915.md`. | No dedicated direct-source comparison of this polynomial fixed-codimension phase theorem has been completed. Existing R7 comparisons are finite and do not determine priority. Status `priority_unverified`. | “For the stated explicit fixed-codimension Gaussian family, the phase boundary is `beta=1/(2d)` and the displayed normalizer and joint-TV limits hold.” | “the first dimension-dependent phase transition”; “a general noncompact-fibre theorem”; “novel”; “submission-ready”. |
| **Branch-dependent static matrix polynomial phase law** (Theorem `thm:branch-fixed-matrix-polynomial-phase`) | Fixed integer `d>=1`, fixed `beta in R`, and fixed `A_+,A_- in GL_d(R)`; `F=e^(-x^2/(2d))(1+x^2)^beta A_(sgn x)y`. With `a_s=|det A_s|^(-1)` and `q=d beta`, the three regimes have sign law `p{s}=a_s/(a_++a_-)`, the stated normalizers, and the stated absolute/cumulative escape coordinates. | Conventional proof: `log_tail_branch_fixed_matrix_polynomial_phase_extension.tex`. Atomic derivation: `R7_BRANCH_FIXED_MATRIX_POLYNOMIAL_PHASE_EVIDENCE_20260915.md`. Independent calculation audit: `R7_BRANCH_FIXED_MATRIX_POLYNOMIAL_PHASE_INDEPENDENT_AUDIT_20260915.md`. Current-source mathematical and rendered-build audit: `R7_BRANCH_FIXED_MATRIX_POLYNOMIAL_PHASE_POST_INTEGRATION_AUDIT_20260915.md`. Lean atom `R7_BRANCH_FIXED_MATRIX_POLYNOMIAL_PHASE_LEAN_ATOMS_20260915.md` checks only finite sign-weight algebra and the unequal-weight counterexample. | No dedicated direct theorem-page comparison has been completed for this two-branch matrix phase law. Existing R7 comparisons are finite and do not determine priority. Status `priority_unverified`. | “For the stated two fixed-branch Gaussian family, reciprocal determinants determine the sign weights while the phase boundary and residual normal law remain as displayed.” | “a general variable-matrix theorem”; “a universal fair-sign law”; “first”; “novel”; “submission-ready”. |

## Two-sided criterion trace

`R7_ESCAPE_TWO_SIDED_SIGN_RATIO_CRITERION_{BLUEPRINT,EVIDENCE,INDEPENDENT_AUDIT}_20260914.md`
records the independently audited two-sided extension now integrated as the
eighth manuscript input.  It applies only to independently bounded Borel
coefficients in the displayed `H_eta(x^2)` family with `eta<=1`: the sign
marginal is asymptotic to the ratio of reciprocal cumulative masses and
converges exactly when that ratio does.  Its fully defined alternating
example has constant ratio `2/3` while both individual reciprocal-Cesaro
means oscillate.  Hult--Lindskog 2006 adds a more direct normalized
fixed-tail-measure comparison, and Drasin remains scalar context only. The
two recovered theorem records do not establish priority; this integration
leaves the route `priority_unverified` and makes no priority, joint-TV, or
general-fibre claim.

The independent post-integration audit
`R7_TWO_SIDED_SIGN_RATIO_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`
reconciles that exact current text with the original mathematical audit and
the bounded Drasin comparison. It records the isolated twelve-page build and
page-9 visual check; it does not close a literature or release gate.

The exact current critical conclusion is

```text
Z^c(epsilon)/(epsilon A_L) ->
  (c_+^(-1)+c_-^(-1))/(2 sqrt(2 pi)),

(sgn X, log(1+X^2)/A_L, F_c(X,Y)/epsilon)
  ->_TV pi tensor Unif(0,1) tensor N(0,1),
pi({s}) = c_s^(-1)/(c_+^(-1)+c_-^(-1)).
```

## Historical common-tail material

The common-two-sided-tail proposition is **not an input of the active main
file and is not the current critical claim.**  It remains in these historical
or standalone records:

| artifact | status for the active manuscript |
| --- | --- |
| `log_tail_critical_coefficient_stability_extension.tex` | standalone, not input by `log_tail_main.tex` |
| `log_tail_critical_coefficient_stability_standalone.tex` | standalone, not input by `log_tail_main.tex` |
| `R7_CRITICAL_BOUNDED_NORMAL_COEFFICIENT_STABILITY_20260914.md` | completed atom for the stronger current proposition's special case, not the controlling statement |
| `R7_CRITICAL_COEFFICIENT_STABILITY_AUDIT_20260914.md` | audit of that common-tail special case, not an audit of the entire current manuscript |

When `c_+=c_-=c_infinity`, the active asymmetric theorem implies the former
common-tail formula and a fair sign.  When the two limits differ, a fair-sign
claim is false in general.  Thus the active manuscript must state the
`pi`-weighted sign law and must not advertise fair signs for variable critical
coefficients.

## Text and traceability review

The active manuscript does not presently state an obsolete common-tail result
as its current variable-coefficient conclusion.  Its base theorem's fair
sign is correct because that base coefficient is even; its asymmetric
proposition correctly replaces that conclusion by `pi`.  The phrase “new
evidence constant” in the abstract is mathematically understandable as a
new constant within the displayed extension, but it should be changed to
“the corresponding evidence constant” before an external submission because
“new” can be read as an unsupported novelty claim.

The currently active source comparison section accurately says that the
checked theorems do not directly instantiate the model and that priority is
incomplete.  It does not prove a literature-wide negative.  The old
`R7_EXPANDED_MANUSCRIPT_PROOF_AUDIT_20260914.md` covers only the first two
extensions and contains a historical stale-comment observation; it must not
be cited as an audit of the current five-extension manuscript. For the
log-power asymmetric result, use
`R7_LOGPOWER_ASYMMETRIC_COEFFICIENT_AUDIT_20260914.md`.

## Release language control

Until the direct comparator screen becomes sufficient, use only
scope-qualified phrases such as “we prove,” “for the stated explicit family,”
“the inspected theorem does not directly instantiate this model,” and
“priority remains unverified.”  Do not use “novel,” “new theorem,” “first,”
“unprecedented,” “settles,” “publication-ready,” or “Q2-ready” for any R7
claim.  A successful TeX build and conventional proof audit do not discharge
the primary-source or submission gate.

## Comparator Update (2026-09-15)

Fatalov 2017 is now independently audited in
`R7_FATALOV_2017_COMPACT_MINIMUM_MANIFOLD_INDEPENDENT_AUDIT_20260915.md` and
integrated into the source-comparison section with bounded wording. The audit
corrects the recovery record to identify the recovered document as the
Russian original and B.3 as pointwise strict normal nondegeneracy. The
compact-manifold and scalar-probability boundaries remain the only comparison
conclusions used; priority remains unverified.

The final integration is separately audited in
`R7_FATALOV_2017_POST_INTEGRATION_INDEPENDENT_AUDIT_20260915.md`: it confirms
the primary source scope, translated-journal citation fields, resolved
citation, and isolated 12-page TeX replay. It adds no priority conclusion.

Freire--Vargas (2018) is also integrated after the independently audited
`R7_FREIRE_VARGAS_2018_NONCOMPACT_EQUILIBRIUM_TIGHTNESS_INDEPENDENT_AUDIT_20260915.md`.
It is used only as adjacent normalized noncompact equilibrium-state context:
the checked theorem proves tightness under coercivity and summability and
does not instantiate the R7 escape law. Priority remains unverified.
