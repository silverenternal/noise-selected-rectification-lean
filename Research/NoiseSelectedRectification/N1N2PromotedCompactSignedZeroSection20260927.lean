import Research.NoiseSelectedRectification.N1EuclideanJointCompactSliceWeightBridge20260927
import Research.NoiseSelectedRectification.N2SelectedCellGlobalZeroNormalArea20260926

/-! A signed live-weight area identity on a compact Borel piece of the
original promoted cell's actual zero-normal section. -/

namespace VPSP.N1N2PromotedCompactSignedZeroSection20260927

open MeasureTheory Set Metric
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelFrozenGramInterface
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualBochnerSliceArea VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.N1EuclideanJointCompactSliceWeightBridge20260927
open VPSP.N2SelectedCellIntrinsicInverseGram20260926
open VPSP.N2SelectedCellLocalTangentArea20260926
open VPSP.N2SelectedCellGlobalZeroNormalArea20260926
open VPSP.N2NearLevelCanonicalSubcellCOVAssembly20260926

noncomputable section

/-- The selected image's genuine zero-normal section, cut by one compact
Euclidean tangent ball, has an integrable signed physical weight and an exact
live-Jacobian pullback. Its physical image remains inside the original
promoted cell and the literal zero fibre. -/
theorem exists_promoted_compact_zeroSection_signed_area
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty) (i : ℕ)
    {mu : Measure (NSRSAmbient d)}
    (prior : GaussianPriorCompatibility data mu)
    (psi : NSRSAmbient d → ℝ) (hpsi : Continuous psi) :
    let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let k := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t))
    let J := fun t => normalGramFactor (actualTangentMap data hclean x (p0.fst, t))
    ∃ r > 0,
      let T := selectedZeroNormalSection data hclean howner hnonescape hne i ∩
        closedBall p0.snd r
      MeasurableSet T ∧
      f '' T ⊆ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i ∩
        data.zeroFibre ∧
      IntegrableOn (actualLiveSliceWeight data prior psi) (f '' T)
        (Measure.euclideanHausdorffMeasure k) ∧
      IntegrableOn (fun t => J t * actualLiveSliceWeight data prior psi (f t)) T ∧
      (∫ z in f '' T, actualLiveSliceWeight data prior psi z
          ∂(Measure.euclideanHausdorffMeasure k)) =
        ∫ t in T, J t * actualLiveSliceWeight data prior psi (f t) := by
  let x : NSRSAmbient d := nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i
  let α := nearLevelCanonicalAllocationLabel data hclean howner hnonescape hne i
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  let f := fun t => selectedCellEuclideanInverse data hclean howner hnonescape hne i
    (WithLp.toLp 2 (p0.fst, t))
  obtain ⟨rA, hrA, _, harea⟩ := exists_compact_actualSlice_integrable_signed_area
    data hclean howner x prior α
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property psi hpsi
  obtain ⟨rD, hrD, hD⟩ := exists_owned_ball_actualZeroSlice_derivative
    data hclean x howner α
    (nearLevelCanonicalAllocationBase data hclean howner hnonescape hne i).property
  let r := min rA rD / 2
  have hr : 0 < r := half_pos (lt_min hrA hrD)
  refine ⟨r, hr, ?_⟩
  let T := selectedZeroNormalSection data hclean howner hnonescape hne i ∩ closedBall p0.snd r
  have hT : MeasurableSet T :=
    (measurableSet_selectedZeroNormalSection data hclean howner hnonescape hne i).inter
      measurableSet_closedBall
  have hTA : T ⊆ closedBall p0.snd rA := by
    intro t ht
    exact closedBall_subset_closedBall
      ((half_le_self (lt_min hrA hrD).le).trans (min_le_left _ _)) ht.2
  have hTD : T ⊆ ball p0.snd rD := by
    intro t ht
    exact closedBall_subset_ball
      ((half_lt_self (lt_min hrA hrD)).trans_le (min_le_right _ _)) ht.2
  have heq : ∀ t ∈ T, f t = actualZeroSlice data hclean x t := by
    intro t ht
    change selectedCellEuclideanInverse data hclean howner hnonescape hne i
      (WithLp.toLp 2 (p0.fst, t)) = actualZeroSlice data hclean x t
    rw [selectedCellEuclideanInverse_zeroNormal_eq_inverseTangentSlice]
    exact (hD t (hTD ht)).1.symm
  have himage : f '' T = actualZeroSlice data hclean x '' T :=
    Set.image_congr heq
  obtain ⟨hint, hintSource, hidentity⟩ := harea T hTA hT
  have hsubset : f '' T ⊆
      nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne i ∩ data.zeroFibre := by
    have hfull := selectedZeroNormalSection_inverse_image_eq_physical_zero_cell
      data hclean howner hnonescape hne i
    intro z hz
    rw [← hfull]
    exact Set.image_mono (Set.inter_subset_left) hz
  refine ⟨hT, hsubset, ?_, ?_, ?_⟩
  · rwa [himage]
  · apply hintSource.congr_fun _ hT
    intro t ht
    exact congrArg (fun z => normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) *
      actualLiveSliceWeight data prior psi z) (heq t ht).symm
  · rw [himage]
    calc
      _ = ∫ t in T, normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) *
          actualLiveSliceWeight data prior psi (actualZeroSlice data hclean x t) := hidentity
      _ = _ := by
        apply setIntegral_congr_fun hT
        intro t ht
        exact congrArg (fun z => normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) *
          actualLiveSliceWeight data prior psi z) (heq t ht).symm

end
end VPSP.N1N2PromotedCompactSignedZeroSection20260927

#print axioms VPSP.N1N2PromotedCompactSignedZeroSection20260927.exists_promoted_compact_zeroSection_signed_area
