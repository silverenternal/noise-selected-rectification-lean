# Route-A final theorem dependency audit (2026-09-26)

## Result

`P2N3RouteAFinalCertifiedPosteriorTheorem20260926.routeA_conditional_final_certified_posterior`
is a valid Lean theorem, but its conclusion is a conjunction of two **independent**
claims. The physical triple-tail estimate does not feed the bounded-Lipschitz
(BL) conclusion. It is therefore not yet a certified posterior convergence
theorem whose physical majorant proves the required reassembly tail.

## Hypothesis consumption in the exact proof

| Hypothesis group | Consumed by the physical finite-head branch | Consumed by the BL branch |
| --- | --- | --- |
| `hf`, `hν`, `hC` (embedding and measure certificate) | yes | no |
| `hE`, `hs` (allocated source sets) | yes | no |
| `hfinite`, `majorant` (source budget) | yes | no |
| `hq₁`–`hq₃`, `hdom₁`–`hdom₃` (three target observables) | yes | no |
| `hδ` (physical-tail tolerance) | yes | no |
| `hcell` (fixed-cell limits) | no | yes |
| `htail` (law/limit-law comparison tail) | no | yes |

The proof defines `hhead` using
`exists_finset_uniform_physical_triple_tail_lt_of_common_majorant`,
defines `hbl` using
`boundedLipschitzConverges_of_common_cell_observable_tail law limitLaw cellValue cellLimit hcell htail`,
then returns `⟨hhead, hbl⟩`. The physical `head` is not passed to `htail` or
the BL assembly. `P2N3CertifiedPhysicalBLAssembly20260926` has the same
independence: its image-integral estimate and its BL conclusion are separate
branches; the latter consumes a caller-supplied `htail`.

There is also no relation in the final theorem between `q₁`–`q₃` or `ν a i`
and the literal posterior `law`, its `cellValue`, or `limitLaw`. In particular,
one could choose zero physical observables and a zero source majorant while
choosing an unrelated nonconvergent law; all physical-tail hypotheses and
fixed-cell zero limits would hold, but the separate `htail` premise would
fail. Thus the missing implication cannot be obtained from the current
certificate assumptions alone.

## Required bridge before promotion

An actual Route-A convergence theorem must identify or bound the omitted
posterior observable by the *same* physical finite-head tail and control the
limit-law omitted term on that head. A suitable typed interface must include:

1. a relation from actual posterior/cell observables to the physical
   `ν a i` integrals, with normalization and sign/absolute-value control;
2. a real-valued conversion of the finite `ENNReal` triple tail, uniform in
   the small-noise parameter;
3. a target-side comparison tail for `limitLaw` using a compatible head;
4. fixed-cell limits for those very cell observables.

Only after these premises are produced or explicitly linked can the physical
majorant discharge `htail`. Merely packaging `hhead` and a separately assumed
`htail` in one declaration does not close this gap. The current Lean theorem
remains correct as a conjunction, and the Route-A gate remains open.

`P2N3RouteAPhysicalTailBLBridge20260926` now proves the analytic implication,
including a specialization that consumes the actual Route-A common-majorant
producer. It requires explicit law-side and limit-law-side inequalities against
the same physical triple tail. Those two inequalities have **not** been
derived from the literal NSR posterior; this is the remaining typed producer
boundary, alongside fixed-cell limits.
