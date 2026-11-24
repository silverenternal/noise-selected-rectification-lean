import Research.NoiseSelectedRectification.P2ActualBochnerSliceArea
import Research.NoiseSelectedRectification.P2OwnedSliceNormalGramContinuity

/-!
# N1 compact-cell live-slice integrability transport

This atom transports the literal Gaussian-over-live-normal-Gram weight across
the checked fixed-slice area formula on a single owned compact cell.  It only
uses continuous observables; compactness alone does not make an arbitrary
measurable real observable integrable.  It contains no tube, coarea,
canonical-charge, global-assembly, or posterior assertion.
-/

namespace VPSP.N1NormalIntegrabilityTransport20260924
open MeasureTheory Set Metric Filter Topology
open VPSP.P1CleanStratumLocalGeometry VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSFixedLevelSlice VPSP.P2ActualTangentSliceArea VPSP.P2ActualInverseTangentJacobian
open VPSP.P2ActualBochnerSliceArea VPSP.P2NSRSGaussianPriorCompatibility
open VPSP.P2OwnedSliceNormalGramContinuity
noncomputable section
variable {d m : ℕ} {ι : Type*} [Countable ι]

theorem exists_owned_actualLiveSliceWeight_integrableOn
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) (howner : HasLocalStratumOwnership data)
    {mu : Measure (NSRSAmbient d)} (prior : GaussianPriorCompatibility data mu)
    (alpha : ι) (hx : x ∈ data.stratum alpha) (psi : NSRSAmbient d → ℝ)
    (hpsi : Continuous psi) :
    let p0 := euclideanRankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x x
    let n := Module.finrank ℝ
      (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
    ∃ r > 0, ∀ cell ⊆ closedBall p0.snd r, MeasurableSet cell →
      IntegrableOn (actualLiveSliceWeight data prior psi)
        (actualZeroSlice data hclean x '' cell)
        (Measure.euclideanHausdorffMeasure n) := by
  let p0 := euclideanRankSelectedProductCoordinate data.forward
    (hclean.1.of_le (by norm_num)) x x
  obtain ⟨rA, hrA, harea⟩ := exists_owned_actualZeroSlice_bochner_area data hclean x howner alpha hx
  obtain ⟨rC, hrC, hslice, hJ⟩ := exists_actualSlice_continuous_density_closedBall data hclean x howner alpha hx
  obtain ⟨rD, hrD, hD⟩ := exists_owned_ball_actualZeroSlice_derivative data hclean x howner alpha hx
  obtain ⟨rN, hrN, hmem, hrank, hgram, hinv⟩ :=
    exists_owned_inverseSlice_normalGram_continuous_ball data hclean howner alpha hx
  -- aligns the two coordinate base conventions
  have hbase : (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2 = p0.snd := by
    have hp : WithLp.ofLp p0 = rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x :=
      congrFun (rankSelectedProductCoordinate_eq_chart data.forward
        (hclean.1.of_le (by norm_num)) x) x
    exact (congrArg Prod.snd hp).symm
  rw [hbase] at hmem hrank hgram hinv
  let r := min rA (min rC (min rD rN)) / 2
  have hpos : 0 < min rA (min rC (min rD rN)) := lt_min hrA (lt_min hrC (lt_min hrD hrN))
  refine ⟨r, half_pos hpos, ?_⟩
  intro cell hcell hcellmeas
  have hr_le_A : r ≤ rA := by
    calc r = min rA (min rC (min rD rN)) / 2 := rfl
         _ ≤ min rA (min rC (min rD rN)) := half_le_self (le_of_lt hpos)
         _ ≤ rA := min_le_left _ _
  have hr_le_C : r ≤ rC := by
    calc r = min rA (min rC (min rD rN)) / 2 := rfl
         _ ≤ min rA (min rC (min rD rN)) := half_le_self (le_of_lt hpos)
         _ ≤ rC := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_D : r ≤ rD := by
    calc r = min rA (min rC (min rD rN)) / 2 := rfl
         _ ≤ min rA (min rC (min rD rN)) := half_le_self (le_of_lt hpos)
         _ ≤ rD := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le_N : r ≤ rN := by
    calc r = min rA (min rC (min rD rN)) / 2 := rfl
         _ ≤ min rA (min rC (min rD rN)) := half_le_self (le_of_lt hpos)
         _ ≤ rN := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsubA : cell ⊆ closedBall p0.snd rA := hcell.trans (closedBall_subset_closedBall hr_le_A)
  have hsubC : cell ⊆ closedBall p0.snd rC := hcell.trans (closedBall_subset_closedBall hr_le_C)
  have hballD : closedBall p0.snd r ⊆ ball p0.snd rD :=
    closedBall_subset_ball (lt_of_lt_of_le (half_lt_self hpos)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hballN : closedBall p0.snd r ⊆ ball p0.snd rN :=
    closedBall_subset_ball (lt_of_lt_of_le (half_lt_self hpos)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hsliceCell : ContinuousOn (actualZeroSlice data hclean x) (closedBall p0.snd r) :=
    hslice.mono (closedBall_subset_closedBall hr_le_C)
  have hinvActual : ContinuousOn (fun t => (data.normalGram (actualZeroSlice data hclean x t))⁻¹) (closedBall p0.snd r) := by
    refine (hinv.mono hballN).congr ?_
    intro t ht
    exact congrArg (fun z => (data.normalGram z)⁻¹) (hD t (hballD ht)).1
  have hpull : ContinuousOn (fun t => actualLiveSliceWeight data prior psi
      (actualZeroSlice data hclean x t)) (closedBall p0.snd r) := by
    have hmain := (prior.continuous_gaussianDensity.comp_continuousOn hsliceCell).mul
      (hpsi.comp_continuousOn hsliceCell)
    have hh := hmain.mul hinvActual
    refine hh.congr ?_
    intro t ht
    dsimp [actualLiveSliceWeight]
    rw [div_eq_mul_inv]
  have hsourceCont : ContinuousOn (fun t =>
      normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) *
        actualLiveSliceWeight data prior psi (actualZeroSlice data hclean x t)) (closedBall p0.snd r) :=
    (hJ.mono (closedBall_subset_closedBall hr_le_C)).mul hpull
  have hsource : IntegrableOn (fun t =>
      normalGramFactor (actualTangentMap data hclean x (p0.fst, t)) *
        actualLiveSliceWeight data prior psi (actualZeroSlice data hclean x t)) (closedBall p0.snd r) := by
    exact hsourceCont.integrableOn_compact (isCompact_closedBall _ _)
  have hsourceCell := hsource.mono_set hcell
  exact (harea cell hsubA hcellmeas (actualLiveSliceWeight data prior psi)
    (measurable_actualLiveSliceWeight data hclean prior psi hpsi.measurable)).1.mpr hsourceCell
end

#print axioms VPSP.N1NormalIntegrabilityTransport20260924.exists_owned_actualLiveSliceWeight_integrableOn
