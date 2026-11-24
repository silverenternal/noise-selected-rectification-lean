# Periodic simple-root profile class: full evidence consumer

## Exact statement and dependency

For a `PeriodicSimpleRootProfile` and `0 < rho ≤ 1/4`, define true evidence
as the standard Gaussian normalizing constant times the integral of the
actual `profileClassDensity` over the entire plane. Split the plane into
the open sheet strip, the physical union of root boxes of radius `rho`, and
the complement. The existing `N2ProfileClassPhysicalCemetery20260927`
theorem proves this exact split and, from periodic simple-root geometry,
the complement is `o(ε²)`. The existing
`N2ProfileClassSheetSecondOrder20260927` theorem identifies the sheet mass
as `L ε + o(ε²)` with `L=profileSheetFirstCoefficient profile`.

The isolated producer still owes the **physical union**, rather than only
individual root boxes: its required interface is
`rootUnionMass(ε)/ε² → A`, with `rootUnionMass` built from precisely the
same `profileClassRootBox` and density as the split. Under that one explicit
hypothesis, the full-evidence consumer proves
`(E(ε)-L ε-A ε²)/ε² → 0`.

## Paper proof atoms

1. Multiply the established exact physical split by the Gaussian prior
   normalizing constant. Definitional equality identifies the sheet's
   density with the prior sheet module's `profilePhysicalDensity` and its
   strip with `profileOpenSheetTube`.
2. Apply the sheet `o(ε²)` theorem, the isolated union limit interface,
   and the independently proved cemetery energy-gap limit.
3. Apply `twoTerm_of_physical_partition` with `q=1` and sheet second
   coefficient `B=0`. This gives the claimed true full-evidence remainder.

The consumer can compile while the isolated producer is in progress.
It becomes an unconditional class theorem only when the exact root-union
limit hypothesis is discharged without switching allocations. A periodic
profile with non-summable root weights or overlapping boxes would invalidate
the naive passage from pointwise box coefficients to a union coefficient;
the isolated producer must verify domination and disjointness.

## Verification status

`N2ProfileClassFullEvidenceConsumer20260927.lean` is registered and its
focused build passed (8809 jobs). Its theorem
`profileClassFullEvidence_secondOrder_of_rootUnionLimit` is conditional
exactly on the physical root-union `ε²` limit. The transitive trusted
boundary checked 20153 VPSP declarations; `#print axioms` lists only
`propext`, `Classical.choice`, and `Quot.sound`. The consumer is **passed**;
the unconditional profile-class full evidence theorem was subsequently
closed by `N2ProfileClassTwoTermPositivity20260927.lean` after the
same-physical-union producer bridge passed.
