# O2 physical atlas-to-trace bridge

## What is now formalized

`P1PhysicalBaseTraceAdapter.lean` closes a concrete bookkeeping gap in the
countable posterior-law route. Given a countable Borel atlas `(U_i)` on the
base fibre and an a.e. cover for the intended base measure, it uses the
literal least-index cells

\[
  A_i=U_i\setminus\bigcup_{j<i}U_j
\]

and proves all of the following in Lean:

1. every `A_i` is measurable;
2. the `A_i` are pairwise disjoint;
3. their union is exactly the original atlas union;
4. their indicator functions form the required a.e. sum-one
   `BaseTracePartition`.

Thus chartwise limiting coefficients are reassembled through a physical
allocation, rather than through a caller-provided trace family or an overlap
multiplicity. The companion `P1DisjointBaseCellTrace.lean` makes the same
indicator-to-trace step available when a geometric allocation has already
been constructed by another argument.

`P1SaturatedTubeTrace.lean` additionally proves the missing normal-direction
fact for a controlled single-chart construction. If a tube chart is
injective and its physical cell is the image of `A_i × normal_space`, its
pulled-back indicator is exactly `1_{A_i}(s)` for every normal coordinate and
every noise value. This holds along an arbitrary noise-dependent normal path,
including the rescaled path `epsilon * A(s)^+ w`. The normal trace is
therefore an exact constant identity, not an assumed a.e. limit.

## What it does not prove

This does not create a clean-fibre atlas from a nonlinear map `F`, prove its
Hausdorff/coarea Jacobian, or establish that its union covers the relevant
stratum. Those remain geometric requirements. In particular it does not
turn an abstract chart envelope into a posterior theorem, and it has no
claim about a general nonlinear normal bundle.

## Relevance to P1

For a future nonlinear clean-fibre proof, the required order is now explicit:

1. derive Borel chart domains and an a.e. Hausdorff-base cover from `F`;
2. apply the least-index allocation here;
3. use the induced trace partition to reassemble the single `pi / J` base
   measure;
4. combine it with real tube COV estimates and literal complement decay.

The saturated construction handles the normal trace only while a common
injective chart and normal-direction saturation are available. Distinct chart
images can still intersect, especially across strata; their allocation and
scaled incidence bound remain open. The existing actual-posterior law
consumes the resulting partition, but its analytic premises must still be
proved from those geometric facts.
