import Research.NoiseSelectedRectification.R7PhysicalRawThreePieceReassembly20260923
import Research.NoiseSelectedRectification.R7TargetSquareAnnulusExhaustion20260923

/-!
# R7 physical tagged-annulus exhaustion

This atom aligns the finite physical three-piece tagged-square transport with
strictly positive square annuli.  Each annulus is completed by the target zero
fibre before applying the finite tagged COV; that fibre has certified zero
mass.  The resulting statement is only an unnormalised mass exhaustion for a
fixed Borel normal window.  It does not assert an unbounded coordinate-law,
posterior convergence, or total-variation limit.
-/
namespace VPSP.R7PhysicalTaggedAnnulusExhaustion20260923

open Filter MeasureTheory Set Topology
open VPSP.R7ScalarPhysicalPosteriorObjects20260923
open VPSP.R7PhysicalSourceBindBridge20260923
open VPSP.R7PhysicalRawSquareBranchInterchange20260923
open VPSP.R7SkewBindConditionalTransport20260923
open VPSP.R7PhysicalRawThreePieceReassembly20260923
open VPSP.R7TargetSquareAnnulusExhaustion20260923
open VPSP.R7FiniteThreePieceTaggedSquareReassembly20260923
open VPSP.R7FiniteTargetTaggedSquareBranches20260923
open VPSP.R7FiniteJointWeightedTaggedSquareTransport20260923
open VPSP.R7FinitePositiveBranchMap20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7FiniteProductZeroFibreNullity20260923
noncomputable section

private lemma threePiece_eq_annulus_union_zero (n : ℕ) :
    r7ThreePieceSquareWindow (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) =
      r7TargetSquareAnnulusNat n ∪ zeroXFibre := by
  ext z
  rcases z with ⟨x, u⟩
  simp only [r7ThreePieceSquareWindow, r7PositiveSquareBranchSet,
    r7NegativeSquareBranchSet, r7ZeroSquareBranchSet,
    r7TargetSquareAnnulusNat, zeroXFibre, squareMap, Set.mem_union,
    Set.mem_prod, Set.mem_preimage, Set.mem_Icc, Set.mem_univ, and_true]
  constructor
  · rintro ((hp | hn) | hx0)
    · exact Or.inl hp.2
    · exact Or.inl hn.2
    · exact Or.inr hx0
  · rintro (h | hx0)
    · by_cases hx : 0 < x
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · have hxle : x ≤ 0 := le_of_not_gt hx
        by_cases hx0 : x = 0
        · exact Or.inr hx0
        · exact Or.inl (Or.inr ⟨lt_of_le_of_ne hxle hx0, h⟩)
    · exact Or.inr hx0

/-- Completing a strictly positive square annulus by the isolated zero fibre
leaves the literal target density restriction unchanged. -/
theorem r7TargetJointMeasure_restrict_threePieceNat_eq_annulus
    (L beta : ℝ) (J : Set ℝ) (n : ℕ) :
    (r7TargetJointMeasure L beta J).restrict
      (r7ThreePieceSquareWindow (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) =
      (r7TargetJointMeasure L beta J).restrict (r7TargetSquareAnnulusNat n) := by
  rw [threePiece_eq_annulus_union_zero]
  have hdisj : Disjoint (r7TargetSquareAnnulusNat n) zeroXFibre := by
    refine Set.disjoint_left.2 fun z hz hzero => ?_
    have hpos : 0 < z.1 ^ 2 := by
      have hlow : 1 / ((n : ℝ) + 1) ≤ z.1 ^ 2 := by
        simpa [r7TargetSquareAnnulusNat, squareMap] using hz.1.1
      exact lt_of_lt_of_le (by positivity) hlow
    have hz0 : z.1 = 0 := by simpa [zeroXFibre] using hzero
    simp [hz0] at hpos
  rw [Measure.restrict_union hdisj measurableSet_zeroXFibre]
  have hzero : (r7TargetJointMeasure L beta J).restrict zeroXFibre = 0 := by
    unfold r7TargetJointMeasure
    exact restrict_withDensity_volume_prod_zeroXFibre_eq_zero volume
      (r7TargetJointDensity L beta J)
  rw [hzero, add_zero]

/-- Before the tagged coordinate is applied, the exact physical three-piece
source restriction transports to the positive finite target annulus: the
extra zero fibre is present only to justify finite branch reassembly and has
zero target mass. -/
theorem map_r7RawThreePieceNat_eq_targetAnnulus
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (n : ℕ) :
    Measure.map (r7NormalSkewMap L beta)
      ((scalarPhysicalRawMeasure L beta).restrict
        (r7SourceThreePieceSquarePreimage L beta J
          (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1))) =
      (r7TargetJointMeasure L beta J).restrict (r7TargetSquareAnnulusNat n) := by
  rw [map_r7RawThreePieceSquarePreimage_eq_targetThreePiece L beta J hJ]
  exact r7TargetJointMeasure_restrict_threePieceNat_eq_annulus L beta J n

/-- At each strictly positive natural annulus, the exact physical source
three-piece restriction has the certified two-tag square-coordinate image.
The isolated zero fibre is retained until the finite reassembly theorem removes
it by its verified target-density nullity. -/
theorem map_squareSignJointMap_map_r7RawThreePieceNat_eq_twoTaggedBranches
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) (n : ℕ) :
    Measure.map squareSignJointMap
      (Measure.map (r7NormalSkewMap L beta)
        ((scalarPhysicalRawMeasure L beta).restrict
          (r7SourceThreePieceSquarePreimage L beta J
            (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)))) =
      Measure.map tagPosJointMap
        (r7TargetSquareCoordinateBranch L beta J
          (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) +
        Measure.map tagNegJointMap
          (r7TargetSquareCoordinateBranch L beta J
            (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := by
  exact map_squareSignJointMap_map_r7RawThreePieceSquarePreimage_eq_twoTaggedBranches
    L beta J hJ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
    (one_div_pos.mpr (by positivity : 0 < (n : ℝ) + 1))
    (by
      calc
        1 / ((n : ℝ) + 1) ≤ 1 / 1 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ ≤ (n : ℝ) + 1 := by linarith)

/-- The raw masses of the finite physical three-piece source restrictions
exhaust the mass of the exact normal-window physical law.  This follows from
normal-skew COV and the certified null-zero-fibre positive-annulus exhaustion.
It is a mass statement only. -/
theorem tendsto_r7RawThreePieceNat_mass
    (L beta : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    Tendsto
      (fun n : ℕ =>
        (Measure.map (r7NormalSkewMap L beta)
          ((scalarPhysicalRawMeasure L beta).restrict
            (r7SourceThreePieceSquarePreimage L beta J
              (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)))) Set.univ)
      atTop
      (𝓝 ((Measure.map (r7NormalSkewMap L beta)
        ((scalarPhysicalRawMeasure L beta).restrict
          (r7SourceNormalWindow L beta J))) Set.univ)) := by
  have hlim := tendsto_r7TargetJointMeasure_squareAnnulus_mass L beta J hJ
  simp_rw [map_r7RawThreePieceNat_eq_targetAnnulus L beta J hJ] 
  have hfull :
      Measure.map (r7NormalSkewMap L beta)
        ((scalarPhysicalRawMeasure L beta).restrict (r7SourceNormalWindow L beta J)) =
      r7TargetJointMeasure L beta J := by
    change Measure.map (fun p : ℝ × ℝ =>
      (p.1, r7NormalScale L beta p.1 p.2))
      ((scalarPhysicalRawMeasure L beta).restrict (r7SourceNormalWindow L beta J)) = _
    exact VPSP.R7FiniteTargetTaggedSquareBranches20260923.map_r7RawNormalWindow_eq_targetJointDensity
      L beta J hJ
  rw [hfull]
  exact hlim

end
end VPSP.R7PhysicalTaggedAnnulusExhaustion20260923

#print axioms VPSP.R7PhysicalTaggedAnnulusExhaustion20260923.map_r7RawThreePieceNat_eq_targetAnnulus
#print axioms VPSP.R7PhysicalTaggedAnnulusExhaustion20260923.map_squareSignJointMap_map_r7RawThreePieceNat_eq_twoTaggedBranches
#print axioms VPSP.R7PhysicalTaggedAnnulusExhaustion20260923.tendsto_r7RawThreePieceNat_mass
