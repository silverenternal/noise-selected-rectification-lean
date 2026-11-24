# R7 full-posterior / candidate triangle-L1 bridge

**Stage:** 02 coordinate/reference middleware.  
**Status:** `in_progress` until its Lean atom and audit replay pass.

## Exact target

On the literal `scalarPhysicalReferenceMeasure`, distinguish three real
functions:

- `scalarPhysicalPosteriorDensity L beta`: the normalized full physical
  posterior;
- `r7SelectedRootPhysicalCandidateDensity L beta T n`: selected-head,
  separately normalized candidate;
- an arbitrary integrable comparison density `u`.

Prove the density half-L1 triangle interface

\[
 d(P,u) \le d(P,Q)+d(Q,u),
\]

and specialize its first term using the existing exact identity
`d(P,Q)=posteriorMass(headᶜ)`.  This lets a future full-to-uniform proof use a
separate candidate-to-uniform estimate without ever identifying `Q` with `P`.

## Preconditions and failure gate

All three functions must be integrable against the **same literal reference**.
No result may treat the selected candidate as the full posterior, nor infer a
uniform limit in the absence of an actual `Q→u` theorem.  A moving target or a
different reference requires a separate coordinate/reference transport.
