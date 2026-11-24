import Research.NoiseSelectedRectification.P2NSRSFixedGridCOVValidityLayers20260925

/-!
# Quantitative replacement for the chosen moving IFT chart

The pointwise `OpenPartialHomeomorph` chosen by the qualitative inverse
function theorem has no natural moving source.  This file does not try to
regularize that choice.  Instead it uses the globally defined canonical
product-coordinate map itself and proves injectivity on a quantitative ball
from closeness of its derivative to the identity.  Thus the resulting local
COV certificate is independent of membership in the chosen IFT source.
-/

namespace VPSP.N1MovingCentreQuantitativeReplacementChart20260925

open Filter MeasureTheory Set Topology Metric
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1RankSelectedProductChartRegularity
open VPSP.P2NSRSCleanStratumCompatibility VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell VPSP.P2NSRSOwnedLocalCOVCell
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- A derivative which stays within a strict contraction of the identity
forces injectivity on a convex set.  This is the quantitative inverse step
needed here; it does not invoke any chosen local-homeomorphism source. -/
theorem injOn_of_fderiv_close_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (s : Set E) (hs : Convex ℝ s)
    (hdiff : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hclose : ∀ z ∈ s,
      ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ)) :
    Set.InjOn f s := by
  intro a ha b hb hab
  have hmv := hs.norm_image_sub_le_of_norm_fderiv_le'
    hdiff hclose ha hb
  rw [hab, sub_self, zero_sub, ContinuousLinearMap.id_apply, norm_neg] at hmv
  have hzero : ‖b - a‖ = 0 := by nlinarith [norm_nonneg (b - a)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The replacement chart as an explicit formula, before any qualitative IFT
source is selected. -/
def quantitativeReplacementChart
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) : NSRSAmbient d → NSRSAmbient d :=
  fun z => canonicalTargetToAmbient data hclean x
    (rankSelectedProductCoordinate data.forward
      (hclean.1.of_le (by norm_num)) x z)

/-- The explicit replacement formula agrees pointwise with the old local COV
map.  This equality permits reuse of derivative and COV lemmas without
importing the independently chosen source into the replacement contract. -/
theorem quantitativeReplacementChart_eq_localCOVCellChart
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d) :
    quantitativeReplacementChart data hclean x =
      localCOVCellChart data hclean x (canonicalTargetToAmbient data hclean x) := by
  funext z
  unfold quantitativeReplacementChart localCOVCellChart
  rw [rankSelectedProductCoordinate_eq_chart]
  rfl

/-- Full local COV contract for the quantitative replacement chart.  The
omitted field is deliberate: there is no claim that this ball is contained
in Mathlib's independently chosen IFT source. -/
def IsQuantitativeReplacementOwnedCOVCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ) : Prop :=
  0 < r ∧ 0 < c ∧
    MeasurableSet (localCOVCellSource (x : NSRSAmbient d) r) ∧
    Set.InjOn (localCOVCellChart data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean x))
      (localCOVCellSource (x : NSRSAmbient d) r) ∧
    Measurable (localCOVCellChart data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean x)) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      HasFDerivWithinAt
        (localCOVCellChart data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean x))
        (localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean x) z)
        (localCOVCellSource (x : NSRSAmbient d) r) z) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      c ≤ |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean x) z).det|) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean x) z).det - 1| < 1) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      z ∈ data.stratum alpha ↔
        rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈
          ({derivativeRangeProjection
              (fderiv ℝ data.forward (x : NSRSAmbient d))
              (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ)) ∧
    (∀ z ∈ localCOVCellSource (x : NSRSAmbient d) r,
      data.forward z = data.target ↔ z ∈ data.stratum alpha)

/-- The canonical explicit coordinate has a quantitative owned COV ball at
every stratum point.  Its injectivity is proved from the derivative modulus,
not inherited from the selected partial homeomorphism. -/
theorem exists_quantitativeReplacementOwnedCOVCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    ∃ r c : ℝ, IsQuantitativeReplacementOwnedCOVCell
      data hclean alpha x r c := by
  let chart := localCOVCellChart data hclean (x : NSRSAmbient d)
    (canonicalTargetToAmbient data hclean x)
  let D : NSRSAmbient d → ℝ := fun z =>
    (localCOVCellDerivative data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean x) z).det
  have hDcont : Continuous D := ContinuousLinearMap.continuous_det.comp
    ((contDiff_ambientizedRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean x)).continuous_fderiv one_ne_zero)
  have hbaseD : D x = 1 := by
    dsimp [D]
    rw [fderiv_canonical_localCOVCellChart_base]
    change (LinearMap.id : NSRSAmbient d →ₗ[ℝ] NSRSAmbient d).det = 1
    exact LinearMap.det_id
  have hderivCont : Continuous (fderiv ℝ chart) :=
    (contDiff_ambientizedRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean x)).continuous_fderiv one_ne_zero
  have hbaseDeriv : fderiv ℝ chart x = ContinuousLinearMap.id ℝ (NSRSAmbient d) := by
    exact fderiv_canonical_localCOVCellChart_base data hclean x
  have hnearDeriv : {z | ‖fderiv ℝ chart z - ContinuousLinearMap.id ℝ (NSRSAmbient d)‖ <
      (1 / 2 : ℝ)} ∈ 𝓝 (x : NSRSAmbient d) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt
        ((hderivCont.sub
          (continuous_const : Continuous (fun _ : NSRSAmbient d =>
            ContinuousLinearMap.id ℝ (NSRSAmbient d)))).norm)
        continuous_const
    · simp [hbaseDeriv]
  have hnearDet : {z | (1 / 2 : ℝ) < |D z| ∧ |D z - 1| < 1} ∈
      𝓝 (x : NSRSAmbient d) := by
    apply Filter.inter_mem
    · apply IsOpen.mem_nhds
      · exact isOpen_lt continuous_const hDcont.abs
      · change (1 / 2 : ℝ) < |D x|
        rw [hbaseD, abs_one]
        norm_num
    · apply IsOpen.mem_nhds
      · exact isOpen_lt (hDcont.sub continuous_const).abs continuous_const
      · change |D x - 1| < (1 : ℝ)
        rw [hbaseD, sub_self, abs_zero]
        norm_num
  rcases hclean.2 alpha (x : NSRSAmbient d) x.property with
    ⟨uCompat, huCompat, hcompat⟩
  rcases howner alpha (x : NSRSAmbient d) x.property with
    ⟨uOwner, huOwner, hOwner⟩
  have hgood : ({z | ‖fderiv ℝ chart z - ContinuousLinearMap.id ℝ (NSRSAmbient d)‖ <
      (1 / 2 : ℝ)} ∩ {z | (1 / 2 : ℝ) < |D z| ∧ |D z - 1| < 1} ∩
      uCompat ∩ uOwner) ∈ 𝓝 (x : NSRSAmbient d) := by
    exact Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem hnearDeriv hnearDet) huCompat) huOwner
  rcases Metric.mem_nhds_iff.mp hgood with ⟨r, hr, hball⟩
  refine ⟨r, 1 / 2, ?_⟩
  unfold IsQuantitativeReplacementOwnedCOVCell
  refine ⟨hr, by norm_num, localCOVCellSource_measurable _ _, ?_,
    localCOVCellChart_measurable _ _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · apply injOn_of_fderiv_close_id chart _ (convex_ball _ _)
    · intro z hz
      exact (contDiff_ambientizedRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d)
        (canonicalTargetToAmbient data hclean x)).differentiable one_ne_zero z
    · intro z hz
      exact (hball hz).1.1.1.le
  · intro z hz
    exact localCOVCell_hasFDerivWithinAt data hclean (x : NSRSAmbient d) z
      (canonicalTargetToAmbient data hclean x) _
  · intro z hz
    exact (hball hz).1.1.2.1.le
  · intro z hz
    exact (hball hz).1.1.2.2
  · intro z hz
    have hzCompat : z ∈ uCompat := (hball hz).1.2
    have htarget : data.forward x = data.target :=
      forward_eq_target_of_mem_stratum data alpha x.property
    have hprojected :
        rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) (x : NSRSAmbient d) z ∈
          ({derivativeRangeProjection
              (fderiv ℝ data.forward (x : NSRSAmbient d))
              (data.forward (x : NSRSAmbient d))} ×ˢ Set.univ) ↔
        derivativeRangeProjection
          (fderiv ℝ data.forward (x : NSRSAmbient d)) (data.forward z) =
        derivativeRangeProjection
          (fderiv ℝ data.forward (x : NSRSAmbient d)) (data.forward x) := by
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      rw [rankSelectedOrthogonalProductChart_fst]
    rw [hprojected]
    constructor
    · intro hzStratum
      have hzTarget := forward_eq_target_of_mem_stratum data alpha hzStratum
      simpa [htarget, hzTarget]
    · intro hzProjected
      have hzEq : data.forward z = data.forward x := hcompat hzCompat hzProjected
      apply (hOwner ((hball hz).2)).1
      simpa [htarget] using hzEq
  · intro z hz
    exact hOwner ((hball hz).2)

/-- Borel images of replacement subcells require only the quantitative
injectivity certificate; no selected-source containment is used. -/
theorem measurableSet_replacementChart_image_of_subset
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsQuantitativeReplacementOwnedCOVCell
      data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)} (hcell : MeasurableSet cell)
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r) :
    MeasurableSet (quantitativeReplacementChart data hclean x '' cell) := by
  rw [quantitativeReplacementChart_eq_localCOVCellChart]
  rcases hcertificate with
    ⟨_, _, _, hinj, _, _, _, _, _, _⟩
  exact measurable_image_of_fderivWithin hcell
    (fun z _ => localCOVCell_hasFDerivWithinAt data hclean
      (x : NSRSAmbient d) z (canonicalTargetToAmbient data hclean x) cell)
    (hinj.mono hsub)

/-- The standard square change-of-variables formula runs directly on every
Borel replacement subcell.  This is the operational replacement for the old
reciprocal-grid COV consumer. -/
theorem integralOn_replacementChart_image_eq_integralOn_actualDerivative_of_subset
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (r c : ℝ)
    (hcertificate : IsQuantitativeReplacementOwnedCOVCell
      data hclean alpha x r c)
    {cell : Set (NSRSAmbient d)} (hcell : MeasurableSet cell)
    (hsub : cell ⊆ localCOVCellSource (x : NSRSAmbient d) r)
    (g : NSRSAmbient d → ℝ) :
    ∫ w in quantitativeReplacementChart data hclean x '' cell, g w =
      ∫ z in cell,
        |(localCOVCellDerivative data hclean (x : NSRSAmbient d)
          (canonicalTargetToAmbient data hclean x) z).det| *
          g (quantitativeReplacementChart data hclean x z) := by
  rw [quantitativeReplacementChart_eq_localCOVCellChart]
  rcases hcertificate with
    ⟨_, _, _, hinj, _, _, _, _, _, _⟩
  exact integralOn_image_eq_integralOn_abs_det_fderiv_mul
    (localCOVCellChart data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean x))
    (localCOVCellDerivative data hclean (x : NSRSAmbient d)
      (canonicalTargetToAmbient data hclean x))
    cell hcell
    (fun z _ => localCOVCell_hasFDerivWithinAt data hclean
      (x : NSRSAmbient d) z (canonicalTargetToAmbient data hclean x) cell)
    (hinj.mono hsub) g

/-- Reciprocal-grid form of the replacement certificate. -/
def IsReciprocalGridQuantitativeReplacementOwnedCOVCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (n : ℕ) : Prop :=
  IsQuantitativeReplacementOwnedCOVCell data hclean alpha x
    (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))

/-- Every replacement ball admits a smaller reciprocal-grid replacement
certificate.  It keeps the existing reciprocal-grid indexing while changing
the downstream chart contract; it does not assert membership in a chosen IFT
source or construct the old `IsCanonicalOwnedCOVCell`. -/
theorem exists_reciprocalGridQuantitativeReplacementOwnedCOVCell
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) (x : data.stratum alpha) :
    ∃ n, IsReciprocalGridQuantitativeReplacementOwnedCOVCell
      data hclean alpha x n := by
  rcases exists_quantitativeReplacementOwnedCOVCell data hclean howner alpha x with
    ⟨r, c, hcert⟩
  rcases hcert with ⟨hr, hc, hmeas, hinj, hchart, hderiv, hdet, hosc, hslice, hownerCell⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hr hc)
  let q : ℝ := 1 / ((n : ℝ) + 1)
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqr : q ≤ r := hn.le.trans (min_le_left _ _)
  have hqc : q ≤ c := hn.le.trans (min_le_right _ _)
  refine ⟨n, ?_⟩
  unfold IsReciprocalGridQuantitativeReplacementOwnedCOVCell
  unfold IsQuantitativeReplacementOwnedCOVCell
  refine ⟨hqpos, hqpos, localCOVCellSource_measurable _ _, ?_, hchart, ?_, ?_, ?_, ?_, ?_⟩
  · exact hinj.mono (Metric.ball_subset_ball hqr)
  · intro z hz
    exact (hderiv z (Metric.ball_subset_ball hqr hz)).mono
      (Metric.ball_subset_ball hqr)
  · intro z hz
    exact hqc.trans (hdet z (Metric.ball_subset_ball hqr hz))
  · intro z hz
    exact hosc z (Metric.ball_subset_ball hqr hz)
  · intro z hz
    exact hslice z (Metric.ball_subset_ball hqr hz)
  · intro z hz
    exact hownerCell z (Metric.ball_subset_ball hqr hz)

#print axioms injOn_of_fderiv_close_id
#print axioms quantitativeReplacementChart_eq_localCOVCellChart
#print axioms exists_quantitativeReplacementOwnedCOVCell
#print axioms exists_reciprocalGridQuantitativeReplacementOwnedCOVCell
#print axioms integralOn_replacementChart_image_eq_integralOn_actualDerivative_of_subset

end
end VPSP.N1MovingCentreQuantitativeReplacementChart20260925
