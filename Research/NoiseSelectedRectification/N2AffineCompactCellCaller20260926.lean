import Research.NoiseSelectedRectification.N1AffineExplicitFibrewisePhysicalReassembly20260924
import Research.NoiseSelectedRectification.N1AffineUniformNormalConstant20260924
import Research.NoiseSelectedRectification.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924

/-!
# Compact-cell caller for the explicit affine allocation

The generic physical `Spec` does not imply compactness of its cells.  In the
explicit affine chart one can discharge that premise whenever the ordered
tangent owner itself has a compact certificate.  The certificate is stated
for the *disjointified* owner, since a measurable subset of a compact parent
need not be compact.  Thus this theorem does not silently turn Borelness into
compactness and is directly usable by a compact-head specialization.
-/
namespace VPSP.N2AffineCompactCellCaller20260926

open Set
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffineFibrewiseDisjointifiedAmbientReassembly20260924
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineDisjointifiedPositiveSquareCOV20260924
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N1AffineUniformNormalConstant20260924

noncomputable section

theorem isCompact_affineExplicitFibrewisePhysicalCell_of_disjointified_tangent_compact
    (q : affineSheetPlaneStratum ()) (R : ℝ)
    (base : ℕ → Set ℝ)
    (hbase : ∀ n, IsCompact (disjointifyCover base n)) (n : ℕ) :
    IsCompact (affineExplicitFibrewisePhysicalCell q
      (affineUniformNormalWindow R) base n) := by
  rw [affineExplicitFibrewisePhysicalCell_eq_inverse_image]
  change IsCompact (affineExplicitProductChartInv q ''
    (affineUniformNormalWindow R ×ˢ disjointifyCover base n))
  apply IsCompact.image
    (isCompact_Icc.prod (hbase n))
    (continuous_affineExplicitProductChartInv q)

end
end VPSP.N2AffineCompactCellCaller20260926

#print axioms
  VPSP.N2AffineCompactCellCaller20260926.isCompact_affineExplicitFibrewisePhysicalCell_of_disjointified_tangent_compact
