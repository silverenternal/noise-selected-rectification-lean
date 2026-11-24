import Research.NoiseSelectedRectification.N1N2CertifiedPromotedChargeTransfer20260926
import Research.NoiseSelectedRectification.P2ActualFullRectangleDCT

/-!
# Incidence of a certified rescaled normal tube with the promoted allocation

The finite-noise integrand is supported in a rescaled rectangle, and its
physical point is the existing Euclidean local inverse applied after normal
rescaling.  Pulling the actual promoted cells back along this map yields an
exact partition of the covered coordinate domain.  A separate cemetery
domain records precisely the coordinates that the promoted allocation does
not cover.  No full-tube coverage or change-of-variables identity is inferred.
-/

namespace VPSP.N1N2CertifiedNormalTubeIncidence20260926

open Set Metric
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualFullRectangleDCT
open VPSP.P2FullRectangleRescaledDCT
open VPSP.N1CertifiedRadiusAnchoredAllocation20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]
  (data : NSRSFibreSkeleton d m ι)
  (hclean : HasCleanStratumCompatibility data)
  (howner : HasLocalStratumOwnership data)
  (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
  (hne : data.zeroFibre.Nonempty)
  (A : CertifiedRadiusAnchoredSliceAllocation data hclean)

/-- The physical point represented by the very raw coordinate used in N1's
finite-noise integral. -/
def rawNormalPhysicalPoint (i : ℕ) (epsilon : ℝ)
    (p : RawCoordinate data (A.anchored.center i : NSRSAmbient d)) :
    NSRSAmbient d :=
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
    (WithLp.toLp 2 (normalAffine p0.fst epsilon p))

/-- The active domain of the N1 normal integral after its tangent restriction.
The rescaled rectangle uses the same centre, radius and `normalAffine` as
`finiteNoiseCellMass`. -/
def rawTubeDomain (i : ℕ) (epsilon : ℝ) :
    Set (RawCoordinate data (A.anchored.center i : NSRSAmbient d)) :=
  let x : NSRSAmbient d := A.anchored.center i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  rescaledRectangle p0.fst (A.radius i)
    (A.anchored.tangentCell i) epsilon

/-- A raw normal coordinate belongs to child `k` precisely when its
physical inverse point lies in the original N2 promoted cell. -/
def rawTubeChild (i k : ℕ) (epsilon : ℝ) :
    Set (RawCoordinate data (A.anchored.center i : NSRSAmbient d)) :=
  rawTubeDomain data hclean A i epsilon ∩
    rawNormalPhysicalPoint data hclean A i epsilon ⁻¹'
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k

/-- The exact off-allocation coordinate domain.  It is the obstruction to
charging the full N1 integral exclusively to promoted N2 children. -/
def rawTubeCemetery (i : ℕ) (epsilon : ℝ) :
    Set (RawCoordinate data (A.anchored.center i : NSRSAmbient d)) :=
  rawTubeDomain data hclean A i epsilon ∩
    rawNormalPhysicalPoint data hclean A i epsilon ⁻¹'
      (nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne)ᶜ

theorem pairwiseDisjoint_rawTubeChild (i : ℕ) (epsilon : ℝ) :
    Pairwise (Function.onFun Disjoint
      (fun k => rawTubeChild data hclean howner hnonescape hne A i k epsilon)) := by
  intro k l hkl
  exact (Disjoint.preimage _
    (pairwiseDisjoint_nearLevelCanonicalAllocatedCell
      data hclean howner hnonescape hne hkl)).mono
      inter_subset_right inter_subset_right

/-- The N2 children cover exactly the part of the N1 raw domain whose
physical point belongs to the existing promoted region. -/
theorem iUnion_rawTubeChild_eq_covered (i : ℕ) (epsilon : ℝ) :
    (⋃ k, rawTubeChild data hclean howner hnonescape hne A i k epsilon) =
      rawTubeDomain data hclean A i epsilon ∩
        rawNormalPhysicalPoint data hclean A i epsilon ⁻¹'
          nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne := by
  change (⋃ k, rawTubeDomain data hclean A i epsilon ∩
      rawNormalPhysicalPoint data hclean A i epsilon ⁻¹'
        nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k) =
    rawTubeDomain data hclean A i epsilon ∩
      rawNormalPhysicalPoint data hclean A i epsilon ⁻¹'
        (⋃ k, nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne k)
  ext p
  constructor
  · intro hp
    rcases Set.mem_iUnion.mp hp with ⟨k, hk⟩
    exact ⟨hk.1, Set.mem_iUnion.mpr ⟨k, hk.2⟩⟩
  · rintro ⟨hp, hk⟩
    rcases Set.mem_iUnion.mp hk with ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨k, ⟨hp, hk⟩⟩

/-- The children and cemetery form an exact partition of the active raw
domain, with no geometric coverage assumption. -/
theorem rawTubeDomain_eq_children_union_cemetery (i : ℕ) (epsilon : ℝ) :
    rawTubeDomain data hclean A i epsilon =
      (⋃ k, rawTubeChild data hclean howner hnonescape hne A i k epsilon) ∪
        rawTubeCemetery data hclean howner hnonescape hne A i epsilon := by
  rw [iUnion_rawTubeChild_eq_covered]
  ext p
  simp only [rawTubeCemetery, Set.mem_union, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_compl_iff]
  tauto

/-- A child-only decomposition of the full N1 raw domain is equivalent to
the precise ambient incidence obligation that every active physical point
lies in the promoted region. -/
theorem rawTube_children_cover_iff_physical_incidence (i : ℕ) (epsilon : ℝ) :
    (⋃ k, rawTubeChild data hclean howner hnonescape hne A i k epsilon) =
      rawTubeDomain data hclean A i epsilon ↔
    rawTubeDomain data hclean A i epsilon ⊆
      rawNormalPhysicalPoint data hclean A i epsilon ⁻¹'
        nearLevelCanonicalAllocatedRegion data hclean howner hnonescape hne := by
  rw [iUnion_rawTubeChild_eq_covered]
  exact inter_eq_left

end
end VPSP.N1N2CertifiedNormalTubeIncidence20260926

#print axioms VPSP.N1N2CertifiedNormalTubeIncidence20260926.pairwiseDisjoint_rawTubeChild
#print axioms VPSP.N1N2CertifiedNormalTubeIncidence20260926.iUnion_rawTubeChild_eq_covered
#print axioms VPSP.N1N2CertifiedNormalTubeIncidence20260926.rawTubeDomain_eq_children_union_cemetery
#print axioms VPSP.N1N2CertifiedNormalTubeIncidence20260926.rawTube_children_cover_iff_physical_incidence
