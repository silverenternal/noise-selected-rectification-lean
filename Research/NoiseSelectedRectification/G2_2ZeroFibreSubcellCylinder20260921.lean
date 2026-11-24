import Research.NoiseSelectedRectification.P2NSRSCylindricalNormalDomain

/-!
# The zero-fibre restriction of one canonical cell is cylindrical

An arbitrary refined *ambient* allocation is not a normal cylinder.  However,
if a subcell is explicitly restricted to the literal zero fibre, its canonical
coordinate representative has the singleton frozen normal coordinate and is
therefore cylindrical.  This is usable for slice geometry only; it cannot
transport positive normal-tube mass.
-/

namespace VPSP.G2_2ZeroFibreSubcellCylinder20260921

open MeasureTheory Set
open VPSP.P1ProjectedDerivativeRankChart VPSP.P1CleanStratumLocalGeometry VPSP.P1RankSelectedProductCoV
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSCanonicalCellCover VPSP.P2NSRSCanonicalNormalTangentSections
open VPSP.P2NSRSPhysicalBaseIncidence VPSP.P2NSRSCylindricalNormalDomain

noncomputable section

/-- Restricting a canonical owned source subcell to `zeroFibre` supplies a
singleton-normal cylinder.  The result has no converse for a general ambient
refined allocation, which need not be zero-fibre restricted. -/
def isCylindricalNormalDomain_of_subset_zeroFibre
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)}
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    (hzero : cell ⊆ data.zeroFibre) :
    IsCylindricalNormalDomain data hclean (x : NSRSAmbient d) cell
      {derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
        (data.forward (x : NSRSAmbient d))} := by
  let a0 := derivativeRangeProjection (fderiv ℝ data.forward (x : NSRSAmbient d))
    (data.forward (x : NSRSAmbient d))
  refine ⟨canonicalOwnedBaseFootprint data hclean (x : NSRSAmbient d) cell,
    Set.mem_singleton _, ?_⟩
  intro a t
  constructor
  · intro hp
    rcases (mem_canonicalOwnedCoordinateSubcell_iff data hclean
      (x : NSRSAmbient d) cell (a, t)).mp hp with ⟨z, hz, hchart⟩
    have hzforward : data.forward z = data.target := by
      exact sub_eq_zero.mp (hzero hz)
    rcases hcertificate with ⟨_, _, _, _, _, _, _, _, _, hslice, hforward⟩
    have hzstratum : z ∈ data.stratum alpha :=
      (hforward z (hsub hz)).mp hzforward
    have hraw : rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈ {a0} ×ˢ univ :=
      (hslice z (hsub hz)).mp hzstratum
    have hsymm := congrArg (canonicalTargetToAmbient data hclean
      (x : NSRSAmbient d)).symm hchart
    have hpair : rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z = (a, t) := by
      calc
        rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z =
            (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)).symm
              (localCOVCellChart data hclean (x : NSRSAmbient d)
                (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) z) := by
          symm
          apply target_coordinate_of_ambientizedRankSelectedProductChart
        _ = (canonicalTargetToAmbient data hclean (x : NSRSAmbient d)).symm
            ((canonicalTargetToAmbient data hclean (x : NSRSAmbient d)) (a, t)) := hsymm
        _ = (a, t) := (canonicalTargetToAmbient data hclean
          (x : NSRSAmbient d)).symm_apply_apply _
    have ha : a = a0 := by
      calc
        a = (a, t).1 := rfl
        _ = (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z).1 :=
          congrArg Prod.fst hpair.symm
        _ = a0 := Set.mem_singleton_iff.mp hraw.1
    subst a
    exact ⟨Set.mem_singleton _, hp⟩
  · rintro ⟨ha, ht⟩
    subst a
    exact ht

end
end VPSP.G2_2ZeroFibreSubcellCylinder20260921

#print axioms VPSP.G2_2ZeroFibreSubcellCylinder20260921.isCylindricalNormalDomain_of_subset_zeroFibre
