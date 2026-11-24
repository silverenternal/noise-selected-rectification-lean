import Research.NoiseSelectedRectification.N1AffinePairSpecificRelativeInteriorCentres20260924
import Research.NoiseSelectedRectification.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924

/-!
# Safe-core candidate atlases cannot have setwise zero-fibre target

This is a caller-level obstruction, rather than a wrapper around a local COV
certificate.  If every pair candidate is required to stay inside the literal
relative-interior core named by its child index, then a nonempty canonical
boundary remainder rules out an exact atlas whose target is the whole zero
fibre.  The proof uses only the exact candidate-cover field and the
pairwise-disjoint child geometry; no measure or COV premise is involved.

Consequently, the missing `candidate_localCOV` field cannot be discharged by
simply declaring the candidates to be the safe cores while retaining the
setwise `candidate_cover` required by `PairSpecificAffineLiveAtlas`.
-/

namespace VPSP.N1AffinePairSpecificSafeCoreAtlasObstruction20260926

open Set
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.G1_2AnchoredSliceAllocationContinuity20260924
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.N1AffinePairSpecificRelativeInteriorCentres20260924
open VPSP.N1AffineCanonicalRelativeInteriorBoundaryMiddleware20260924
open VPSP.N1AffineSetwiseRelativeInteriorCoreCoverObstruction20260924

noncomputable section

abbrev Plane := VPSP.G2_2AffineSheetSkeleton20260923.Plane

theorem no_safeCore_pairSpecificAtlas_target_zeroFibre
    (A : ContinuousFloorRefinedAnchoredSliceAllocation affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility)
    (hnonescape : HasCanonicalNearLevelNonescape affineSheetNSRSSkeleton
      affineSheetNSRSSkeleton_hasCleanStratumCompatibility
      affineSheetNSRSSkeleton_hasLocalStratumOwnership)
    (hne : affineSheetNSRSSkeleton.zeroFibre.Nonempty)
    {LocalCOV : (ℕ × ℕ) → Set Plane → Prop}
    (G : PairSpecificAffineC1CandidateAtlas A hnonescape hne
      affineSheetNSRSSkeleton.zeroFibre LocalCOV)
    (hcandidate_core : ∀ p,
      G.candidate p ⊆ affineAnchoredCanonicalCoreCrossImage
        A hnonescape hne p)
    (k : ℕ)
    (hboundary :
      (affineCanonicalBoundaryRemainder hnonescape hne k).Nonempty) : False := by
  apply no_setwise_pairCandidate_cover_of_boundary_nonempty
    hnonescape hne k hboundary G.candidate (by
      intro p x hx
      exact (show affineAnchoredCanonicalCoreCrossImage A hnonescape hne p ⊆
        affineCanonicalRelativeInteriorCore hnonescape hne p.2 from
        inter_subset_right) (hcandidate_core p hx))
  exact G.candidate_cover

end
end VPSP.N1AffinePairSpecificSafeCoreAtlasObstruction20260926

#print axioms
  VPSP.N1AffinePairSpecificSafeCoreAtlasObstruction20260926.no_safeCore_pairSpecificAtlas_target_zeroFibre
