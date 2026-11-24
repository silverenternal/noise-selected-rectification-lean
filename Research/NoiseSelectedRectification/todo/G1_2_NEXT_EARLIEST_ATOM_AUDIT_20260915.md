# G1-2 next earliest atom audit

Date: 2026-09-15

Status: **the earliest live implication is identified; it is not presently
derivable from the registered NSR-S interfaces.** This is an evidence plan
for a genuinely new geometric atom. It neither promotes nor blocks G1-2.

## Exact earliest implication

The already-derived near-level allocation is a Borel, pairwise-disjoint
family of least-index ambient cells. The first missing implication is

```text
actual near-level allocated ambient cells
  -> a derived measurable physical refinement into local chart pieces
     whose normal sections are controlled by selected literal zero-fibre
     bases, whose ambient reassembly is exact or a.e.-exact, and whose base
     charges are used once.
```

More precisely, for every selected physical descendant `P_j`, a successful
derivation must produce an F-derived inverse chart `Xi_j`, a Borel coordinate
piece `C_j`, a normal window `N_j`, and a tangent base `T_j`, with

```text
P_j = Xi_j '' C_j,
C_j subset N_j x T_j,
C_j at the zero normal coordinate has selected base T_j,
allocated region = disjoint/a.e.-disjoint union_j P_j,
sum_j K_j * literalGqCharge(T_j) <= K * one-time allocated slice charge.
```

The first three lines are the section-control edge; the final two are the
reassembly and no-duplicate-charge edge. Either missing edge prevents use
of the existing canonical tail transfer. This is earlier than a nonlinear
coarea proof: the necessary local product and local physical charge estimates
already exist, but have no derived global pieces to which they apply.

## Why the current implication is false

The finite model in
`P2FiniteLeastIndexAllocationObstruction.lean` sets

```text
U0 = (-2,2) x (-1,1),
U1 = (-1,1) x (-3,3),
D1 = U1 minus U0,
Z  = R x {0}.
```

It kernel-proves both

```text
D1 intersect Z = empty,
(-1,1) x (1,2) subset D1,
0 < volume(D1).
```

Thus least-index disjointification can leave a positive-volume ambient cell
with no own literal zero slice. The general NSR-S guard
`P2NSRSEmptySliceDomination.no_ownSlice_domination_of_empty_slice` then
shows that no finite constant can dominate its positive physical Gaussian
mass by its own zero slice charge. This rules out every proposed theorem
whose only new inputs are Borelness, source containment, disjointness, exact
union reassembly, local COV, or near-level membership.

The same example also rejects source-indexed saturation as an unconditional
repair: assigning the common base to `U0` leaves the positive off-fibre part
of `D1` without a base. Assigning it to `U1` gives the symmetric loss. It
does not say that a suitably strengthened, geometrically constructed NSR-S
refinement is impossible; it says the present generic allocation facts do
not derive one.

## Existing repaired local lemmas

The analytic repair is already available at the proper scope.

| Required local fact | Existing checked declaration | Exact assumption retained |
| --- | --- | --- |
| Exact normal trace in one chart | `P1SaturatedTubeTrace.mem_saturatedTubeImage_iff` | one injective chart and a base-saturated coordinate cell |
| Product mass bound | `P2ProductSectionDomination.lintegral_sectionControlled_le_productEnvelope` | an explicit `B subset N x T0`, measurable window/base, and a product envelope |
| Local physical-to-slice charge | `P2ActualPhysicalChargePrelude.exists_actualPhysicalRectangle_eventually_mass_le_sliceCharge_with_chartGeometry` | one literal clean-stratum point, compatible prior, and its F-derived compact product rectangle |
| Finite compact-core rectangle cover | `P2ActualPhysicalRectangleCoreCover.exists_finset_actualPhysicalChargeRectangles_interior_cover_compact_stratum_core` | a compact subset of one literal stratum |

None constructs `C_j`, identifies its base with an allocated slice piece, or
proves that its physical images reassemble the ambient near-level allocation.
The local results are therefore valid repair components, not a completion of
the earliest implication.

## Lean feasibility and proof plan

The next Lean-facing object should be an internal derived witness, not a new
field of `NSRSFibreSkeleton` and not a hypothesis on the final NSR-S theorem.
It may first be expressed as a predicate over a supplied finite/countable
family with the five displayed properties above. Lean can then prove a
conditional composition theorem by invoking the three local declarations in
the table and the existing canonical slice-tail transfer.

That composition theorem is mechanically feasible, but it is only a wiring
lemma. It must be recorded as conditional and cannot advance G1-2. The
mathematical atom that could advance G1-2 is the derivation of that witness
from the current local chart data. Its proof obligations, in dependency
order, are:

1. Choose physical chart/base incidences before ambient disjointification,
   and prove the selected coordinate domains are Borel.
2. Construct each descendant inside one product normal window times one
   selected tangent base; do not infer this from a Borel pullback.
3. Prove exact or likelihood-a.e. reassembly of the full near-level region,
   including the off-fibre remainder.
4. Map every base set to the existing disjoint literal allocated slice split
   and prove a finite/countable single-charge inequality.
5. Only then compose chart COV, local normal envelope, Hausdorff slice
   identification, and the tail transfer.

Current interfaces establish neither step 2 nor step 3. The physical-overlap
transition theorem only says two inverse charts represent the same point on
an existing overlap; it does not identify normal rays or make distinct chart
windows compatible. The compact-core cover establishes only a literal
stratum-core cover, while the required ambient source head can retain a
positive off-fibre remainder. Consequently there is no honest new Lean
declaration to add from current assumptions beyond the already available
conditional composition.

## Falsification regression and retire condition

Every proposed derived-refinement theorem must first be instantiated against
the `U0`, `U1`, `D1` model. It is invalid if its stated premises accept that
model while concluding either that `D1` is controlled by its own base or that
the base-assigned saturated descendants reassemble `D1`. A proposed route is
retired when it requires, as an unproved premise, any of its intended outputs:
normal saturation/section control, a.e. reassembly, or the single-charge
inequality. Such a wrapper merely renames the G1-2 bridge.

Conversely, the route becomes admissible for implementation only with a new
NSR-S-derived geometric theorem that excludes the finite mechanism by proving
one of the following concrete alternatives:

```text
(a) a common physical tube refinement with exact/a.e. reassembly; or
(b) an a.e.-controlled discarded ambient remainder plus section-controlled
    retained pieces; or
(c) a distinct ambient tail estimate that bounds the off-fibre remainder
    without charging it to an empty literal slice.
```

Only a proof of one alternative, followed by the conditional composition and
an independent audit, can change the G1-2 evidence state.

## Fresh reproduction

From `/home/hugo/codes/noise-selected-rectification-lean`, on 2026-09-15:

```sh
lake env lean Research/NoiseSelectedRectification/P2FiniteLeastIndexAllocationObstruction.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSEmptySliceDomination.lean
lake env lean Research/NoiseSelectedRectification/P2ProductSectionDomination.lean
lake env lean Research/NoiseSelectedRectification/P1SaturatedTubeTrace.lean
```

All four replays exited zero. Their printed axiom reports contain only the
standard `propext`, `Classical.choice`, and `Quot.sound` boundary (the first
saturated membership theorem uses only `propext`). This validates the stated
countermodel and local repair components; it proves no G1-2, G2, posterior,
or publication claim.
