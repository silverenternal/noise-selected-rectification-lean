# N1 local live-slice integrability transport

## Atomic target

On one F-derived owned fixed zero slice, derive a positive closed tangent ball
on which the literal live Gaussian slice density

\[
 z\mapsto \frac{c\,e^{-\lVert z\rVert^2/2}\,\psi(z)}{\operatorname{normalGram}(z)}
\]

is integrable with respect to the intrinsic Hausdorff measure of every Borel
tangent subcell's actual image, whenever `psi` is continuous.  The proof must
transport integrability through the checked actual slice area map rather than
assume that ambient Hausdorff measure is locally finite.

## Inputs and predecessors

* `P2ActualBochnerSliceArea.exists_owned_actualZeroSlice_bochner_area` gives
  the fixed-cell integrability equivalence through its actual area density.
* `P2OwnedSliceNormalGramContinuity` gives live reciprocal-Gram continuity
  along a locally owned, fixed-rank inverse slice.
* The literal Gaussian weight is continuous.

## Proof skeleton

1. Intersect the positive radii for area transport, actual-slice/inverse-slice
   agreement, inverse-slice membership/rank/reciprocal-Gram continuity, and
   continuous actual slice/Jacobian.
2. On the resulting closed ball, show the pulled-back live slice weight is
   continuous, using the literal inverse Gram rather than freezing it at the
   base point.
3. It is integrable on the closed ball for tangent Euclidean Hausdorff measure
   (`= volume` there), hence on each Borel subcell.
4. Apply the exact Bochner area equivalence to transport that integrability to
   the actual image.

## Failure gate and scope

This atom requires a **continuous** observable.  Measurability alone does
not make a real function integrable on a compact tangent cell.  The result is
not a normal-tube integral, coarea theorem, canonical allocation/charge
bridge, global/countable statement, or posterior conclusion.
