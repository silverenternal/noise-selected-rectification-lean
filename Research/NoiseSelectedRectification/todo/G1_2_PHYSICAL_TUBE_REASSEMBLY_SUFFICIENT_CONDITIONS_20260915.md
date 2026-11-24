# G1-2 physical-tube reassembly sufficient conditions (2026-09-15)

Status: **conditional aggregation bridge only; G1-2 and G2-2 remain open.**

`P2G1_2PhysicalTubeReassemblySufficient.lean` first composes the actual
product-section calculation already available in
`P2ProductSectionDomination.lean`.  Its checked finite-head theorem,
`lintegralOn_finite_physicalPieces_le_sum_sectionBudgets`, takes a finite
pairwise-disjoint family `piece i`, explicit containments
`piece i subset normalWindow i x baseSet i`, and a product envelope.  It
derives, by Tonelli and finite reassembly,

```text
integral_(union_i piece i) weight
 <= sum_i (integral_(normalWindow i) normalEnvelope_i)
           * (integral_(baseSet i) baseWeight_i).
```

This is a genuine finite aggregate budget, not a supplied finite-head mass
bound.  Its one geometric premise is exactly the missing measurable refined
physical-base incidence/redistribution containment.  A Borel subcell alone
does not imply that containment, as the existing empty-section obstruction
records.

The same module also records the countable measure-theoretic endpoint that
would be usable after the missing geometric work has been completed.  For one
measure `mu`, it requires a certificate with:

1. actual physical tube sets `T_i` and measurable, pairwise-disjoint refined
   pieces `A_i`, with the literal physical-set identity `union_i A_i = union_i T_i`;
2. an explicit incidence map `owner : Nat -> Nat`, so each refined piece is
   charged to one physical-base index;
3. nonnegative base charges `b_j`, nonnegative multiplicities `m_i`, and
   summability of the displayed sequence `m_i * b_(owner i)`;
4. for a common nonnegative integrable physical density `rho_epsilon`, the
   actual section estimate
   `integral_(A_i) rho_epsilon <= scale(epsilon) * m_i * b_(owner i)`.

It proves the exact reassembly

```text
integral_(union_i T_i) rho_epsilon = sum_i integral_(A_i) rho_epsilon
```

and the global bound

```text
integral_(union_i T_i) rho_epsilon
  <= scale(epsilon) * sum_i m_i * b_(owner i).
```

The countable reassembly proof uses the same `MeasureTheory.integral_iUnion`
interface already used by the concrete P1 countable finite-normal tube
theorem; the Gaussian estimate is then a summable termwise comparison.  The
direct predecessor in the repository is
`P1CountableFiniteNormalTubeMass.rescaled_integralOn_iUnion_chartImage_le_tsum_scaleFreeChartBudget`, which supplies the same conclusion for a much
more structured fixed-rank chart class.

This does not establish any certificate field.  In particular, it does not:

- construct `A_i` from source-valid windows or from a zero-fibre cover;
- prove that a coordinate/source overlap has a measurable single-use physical
  refinement;
- derive a section Gaussian bound from COV, normal Jacobians, or a residual;
- derive summability from an intrinsic `G_q` integral; or
- control the low-energy complement outside `union_i T_i`.

Thus it is an admissible target for a future nonlinear theorem only after it
proves all four displayed inputs for the same physical density and the same
physical tube union.  It does not promote the general closure claim.

Focused replay from the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/P2G1_2PhysicalTubeReassemblySufficient.lean
```
