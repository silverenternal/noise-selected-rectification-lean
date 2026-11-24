# QTDS working manuscript: theorem and proof-dependency audit

Date: 2026-11-24. Scope: the current compacted `working-review-draft/main.tex`
and its three included review fragments. This is an internal, model-assisted
dependency and assumption audit, not an independent human proof review,
formal verification, or a priority determination. It checks whether the
displayed claims have identifiable proof paths and whether the cited
hypotheses are sufficient for those paths; it does not claim a new
line-by-line verification of all inequalities.

## Issues discovered and disposition

1. `prop:compact-base-entry` uses the local-rate part of
   `prop:uniform-bounded-family`. The latter originally also asserted
   `cor:eventual-entrance-law`, whose proof in turn uses compact-base
   entry, producing an avoidable whole-statement dependency cycle. The
   parent editor has removed the latter assertion from the proposition;
   its proof now directly establishes the basin and rate used by compact
   entry. The corollary's family-uniform consequence is instead recorded
   in `rem:entry-family-uniformity` after the corollary.
2. Both `cor:finite-entrance` and `cor:uniform-post-entrance` used
   `mu(V_R) >= 1-delta` as an output of `cor:basin-capture`, while its
   former statement only asserted `V_R subset A` and a mass bound on `A`.
   Its proof already established the stronger rectangle bound; the parent
   editor added that bound to the statement. The later calls now match the
   displayed interface, without adding an assumption.
3. The proof of `prop:genuinely-aperiodic` originally said “Its zeros”
   immediately after introducing `psi`, while `r_k=psi^{-1}(k*pi)` are
   zeros of `g_* = sin(psi)`, not of `psi` itself. This is a wording error
   with the correct zero set used subsequently; the proof now explicitly
   names `g_*` as the function whose zeros are being described.

## Dependency map by result

| Result(s) | Proof inputs and assumptions to preserve |
| --- | --- |
| `prop:local-stability`, `rem:local-rate`, `prop:uniform-rectangle-convergence` | Exact two-step scalar identity; continuity/local boundedness of `g`; invariance of the chosen rectangle. The rectangle estimate is not uniform over an unrestricted initial fibre coordinate. |
| `prop:global-basin-strip`, `thm:parabolic-basin`, `thm:parabolic-crossover` | Scalar basin and two-step recurrence; global boundedness of `g` controls the fibre. Parabolic vector asymptotics exclude scalar finite-capture points, and crossover is uniform only on compact scaled-normal sets. |
| `lem:periodic-admissible`, `prop:aperiodic-family`, `prop:genuinely-aperiodic` | Simple-root compactness for a positive period, respectively explicit sine/coercivity and phase-diffeomorphism estimates. The main class assumes nonempty roots; the appendix's general branch criterion is broader. |
| `lem:geometry`, `lem:sheet-scaling`, `lem:root-cells`, `lem:exterior-suppression` | Literal sheet/root-cell partition, separated roots, common local coercivity and exterior residual gap; standard Gaussian prior. Sheet scaling uses dominated convergence; the countable root sum requires the Gaussian packing bound. These are the inputs, not consequences, of normalized selection. |
| `prop:posterior-assembly`, `thm:global-selection`, `prop:compact-containment`, `cor:quantitative-allocation` | The three unnormalized bounds yield the positive evidence limit and weak/BL law. `prop:compact-containment` uses that evidence bound and earlier tail estimates; the immediately subsequent fixed-interval Gaussian-prior argument covers the rest of `(0,eps_0]`. The root-cell posterior estimate concerns neighborhoods, not mass on the zero-dimensional fibre itself. |
| `thm:normal-coordinate-law` | The sheet rescaling and the already established selection evidence/root-cell/exterior estimates; conditional-on-basin form additionally uses bounded `g` and basin mass tending to one. It is stated before the underlying proofs but the cited path is forward-referenced rather than circular. |
| `cor:finite-time-forward-selection`, `thm:selected-parabolic-laws`, `thm:selected-flow-paths`, `thm:selected-crossover` | Weak selected initial law, continuity of fixed iterates, scalar parabolic recurrence, two-step fibre burn-in, and `H_g`; basin conditioning uses boundedness and `mu(A^c)->0`. Fixed-noise and simultaneous-noise limits have different quantifiers. |
| `thm:supercritical-diagonal`, `thm:supercritical-paths` | Uniform reciprocal-square estimates on annuli away from normal coordinate zero, parity identities, compact truncation using the atomless normal marginal, and bounded-profile fibre alignment. The full path theorem excludes time zero. |
| `thm:subnoise-entrance`, `thm:shrinking-entrance` | Annulus-uniform reciprocal-square estimates with control of all earlier odd/even steps, respectively finite-window uniform crossover and the continuous normal law. Convergence of the mass at zero needs the separate initial-event argument. Any extension outside the basin must be measurable. |
| `prop:uniform-bounded-family`, `prop:compact-base-entry`, `cor:global-selected-basin`, `prop:compact-base-boundary` | After correction 1, scalar basin and local-rate bounds first establish the bounded-family proposition independently. Compact base entry follows by an invariant neighborhood and compactness. The global basin bound derives an explicit evidence lower bound independently of selection; the boundary-layer proposition uses that bound. |
| `cor:selected-finite-entry`, `cor:eventual-entrance-law`, `rem:entry-family-uniformity` | Compact-base entry, boundary-layer bound and bounded-family rate. The countable intersection is Borel and the family version uses the common scalar entry time and a shared uniform bound on `g`. |
| `cor:selected-local-basin`, `cor:basin-capture`, `cor:finite-entrance`, `cor:uniform-post-entrance` | Local stability plus the selected sheet law; the basin-capture proof chooses a rectangle whose limiting sheet mass tends to one. After correction 2, the rectangle mass bound is an explicit output available to the last two corollaries. Their quantitative constants may depend on `g` and the selected rectangle. |
| `prop:escaping-sharpness` | Smooth scalar residual with separated regular roots, `N` disjoint near-root windows and a fixed-compact numerator bound. This is an actual posterior non-tightness witness for a different scalar residual, not a counterexample to the stated admissible planar theorem. |
| `prop:scalar-capture-review`, `prop:scalar-capture-delay-review` | Exact scalar inverse recursion and parity intervals; delay is a scalar stopping-time statement. A planar first-hit assertion must keep the explicit fibre-coordinate distinction. |
| `thm:parameter-noise-window-review` | The same moving parameter in likelihood and map, the predecessor `H_g` law, a uniform finite-measure likelihood comparison, compact-uniform Euler and fibre-alignment estimates, and fixed finite `T`. It does not claim a perturbed global basin or an infinite-time interchange. |
| `prop:branch-criterion`, `prop:local-global-comparison` | Two separated normal bands and whole-plane Gaussian domination for continuous `g`; the small-ball criterion applies to the entire second band. The local-global example uses bounded admissible profiles, the normal-law and trajectory/entrance theorems, and does not assert that the local normal form itself differs. |

## Mechanical checks and limits

Before the final wording fix, the four source files contained 73 labels and
145 `ref`/`eqref` references, with no missing or duplicated labels under a
literal scan. Such a scan does not verify theorem hypotheses or proof
correctness. The source changed while this audit was in progress; the final
review package must be rebuilt and its exact hashes, figure links and
references rechecked. The quoted author-report hypotheses and novelty
comparisons remain a separate source audit. An actual independent human
reader and author sign-off are still outstanding.
