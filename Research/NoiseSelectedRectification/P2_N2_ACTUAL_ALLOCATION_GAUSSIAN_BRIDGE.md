# N2: one physical allocation under the Gaussian-compatible prior

## Statement

Let `A_n` be the already-promoted NSR-S near-level Borel allocation.  If the
actual prior has the explicitly declared form

\[
  \mu(dx)=c\exp(-\lVert x\rVert^2/2)\,dx,\qquad c>0,
\]

then, for every index `n`, every noise level, and every measurable bounded
observable `phi`, the *same physical cell* satisfies

\[
 \int_{A_n} L_\varepsilon\,d\mu
 =\int_{A_n}c w(x)L_\varepsilon(x)\,dx,
\qquad
 \int_{A_n}\phi L_\varepsilon\,d\mu
 =\int_{A_n}c w(x)\phi(x)L_\varepsilon(x)\,dx.
\]

## Predecessors

`P2NSRSActualTubeAllocation` proves that `A_n` is precisely the promoted
near-level allocation consumed by the true-posterior assembly.  
`P2NSRSGaussianPriorCompatibility` proves the general withDensity identity
on any measurable region.

## Lean node and failure mode

`P2NSRSActualAllocationGaussianBridge` instantiates the general identity on
the literal allocation cell and proves that no second cell family has been
introduced.  It is intentionally **not** a local coarea or tail theorem.

Failure is meaningful: if a later estimate is stated for a different cell,
an arbitrary prior, or a separate numerator allocation, it cannot use this
node.  The remaining N1/N2 analytic node is still to derive a nonlinear
normal-coordinate bound for the right-hand side from the one intrinsic
`G_q` field.
