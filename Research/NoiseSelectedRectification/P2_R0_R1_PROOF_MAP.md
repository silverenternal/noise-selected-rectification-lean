# P2-R0/R1 proof map: full-branch OU quotient and terminal path

## Status

The radial OU line has a genuine positive-refresh posterior velocity and a
correct algebraic quotient gate.  It does not yet have the moving,
full-branch zero-refresh limit required by P2-R0, nor the actual terminal
characteristic required by P2-R1.

## What is already proved and why it is insufficient

`RadialTwistPreterminalFullBranchQuotientGate.lean` proves the exact final
algebra: convergence of the retained vector numerator and scalar denominator,
vanishing of the **complete** outside vector numerator and denominator, and a
positive limiting denominator imply convergence of the true
`posteriorVelocity`.

The source-tail route also exposes a real obstruction.  On any closed
preterminal interval, choosing the adaptive source radius `R(c)=2/c` makes
the literal Gaussian tail vanish.  But
`RadialTwistPreterminalUniformSourceTail.lean` proves that the compact-source
kernel bridge multiplier becomes `2 exp(1/c)` and diverges.  Hence the
existing compact bridge plus a Gaussian source tail cannot be closed by a
clever order of limits.  This is a theorem about the current estimate, not a
nonexistence theorem for the radial posterior limit.

## P2-R0: required replacement construction

For fixed `t<1` (later uniformly on `t in [0,T]`, `T<1`), construct one
measurable source partition for the actual positive-refresh kernel:

~~~
source = regular phases disjointUnion caustic phases disjointUnion exterior.
~~~

The partition must be defined from the radial map and its literal phase
geometry, not from a finite truncation.  The proof needs all five steps:

1. **One common moving-source scale.** Choose the source windows from the
   actual zero-refresh phase map and positive-refresh displacement.  The
   kernel comparison must retain target separation so that no global
   `exp(R/2)` compact-bridge factor is introduced.
2. **Regular phases.** On each regular phase, prove a local inverse/rescaling
   formula for both the scalar denominator and vector numerator.
3. **Caustic phases.** Use the existing circle/tube normal calculations only
   after proving a countable physical phase allocation and a common summable
   majorant for both quantities.
4. **Exterior.** Bound the *same* physical complement in numerator and
   denominator.  Small source probability by itself is not enough because the
   numerator carries a velocity displacement.
5. **One quotient.** Assemble the four component limits required by
   `tendsto_posteriorVelocity_of_coreOutside_limits`; never replace the true
   posterior by a retained-core quotient.

The P2-R0 result may claim a preterminal field limit only.  It must state its
filter in `c`, target range, and time range explicitly.

`RadialTwistPreterminalPhasePartition.lean` now closes the geometry-only
starting point of this replacement construction for every `kappa > 0`: the
literal radial half-period cells are measurable, pairwise disjoint, and cover
exactly the remote physical source region `|x|² >= 4`.  Their definition is
independent of refresh, time, target, and finite truncation.  This does not
yet prove that the positive-refresh kernel has a uniform Tannery envelope on
the cells, nor does it decide regular versus caustic contributions; those are
the next analytic R0 obligations.

`RadialTwistPreterminalPhysicalAllocation.lean` refines that starting point
without introducing a cutoff: it fixes one quarter-half-period caustic
half-width, forms the literal countable union of odd-phase annuli, and proves
that these annuli are measurable, pairwise disjoint, and contained in the
remote region. Their literal remote complement and the strict non-remote
exterior are measurable and form an exact disjoint three-way source
allocation. Thus the next regular-phase, caustic-phase, and exterior bounds
have one named physical domain on which both the scalar denominator and vector
numerator must be controlled. This remains a geometry/allocation result; it
does not supply positive-refresh kernel bounds or a zero-refresh quotient.

`RadialTwistPreterminalPhysicalComponents.lean` then ties the allocation to
the genuine positive-refresh objects.  It proves an exact three-piece source
reassembly for every integrable Bochner integrand and specializes it both to
the real scalar source kernel and to the actual vector posterior numerator.
Using the existing target-to-source identity, it also proves that the genuine
finite `posteriorDenominatorReal` is exactly the same three scalar components.
Thus the numerator and denominator now share one literal source partition.
This prevents inconsistent source splits, but it does not yet provide any
regular/caustic/exterior limiting estimate.

## P2-R1: required terminal path construction

P2-R1 begins only after an actual preterminal field/curve exists.  Its path is
required to solve the genuine integral equation

~~~
X_c(t) = X_c(0) + integral_0^t posteriorVelocity_c(s,X_c(s)) ds.
~~~

The endpoint proof must then provide:

1. existence on every `[0,T]`, `T<1`, for that actual field;
2. a spatial tracking estimate that moves fixed-centre field convergence to
   `X_c(t)`;
3. one common `L^1(0,1)` envelope for the advected velocities;
4. one stated two-parameter domination argument when both `c -> 0` and
   `t -> 1` occur.

`RadialTwistCharacteristicEndpointPromotion.lean` gives the valid abstract
promotion under precisely these inputs.  `RadialTwistTerminalAdvectedEnvelope.lean`
also contains a shrinking-spike counterexample proving that fixed-time bounds
or fixed-centre convergence cannot replace the common envelope.  Therefore no
endpoint, RLF, or generator conclusion may be promoted before these four
items are proved for the real posterior field.
