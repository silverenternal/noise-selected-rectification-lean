import Research.NoiseSelectedRectification.N1PeriodicUniformAlternativeForwardIFT20260927
import Research.NoiseSelectedRectification.N2PeriodicCanonicalZeroFibreTubeCriterion20260927
import Research.NoiseSelectedRectification.N1PeriodicExplicitNonlinearSheetCOV20260927
import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian

/-! A coherent alternative periodic source atlas: the sheet uses its explicit
nonlinear chart source and each isolated root uses a common-radius physical
ball on which the real forward map is injective. This atlas is separate from
the original least-grid `Classical.choose` canonical allocation. -/
namespace VPSP.N2PeriodicEquivariantAlternativeAtlas20260927

open Set Metric MeasureTheory
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1PeriodicMixedCodimensionPhysicalAllocation
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSPeriodicCleanCompatibility
open VPSP.N1PeriodicExplicitNonlinearSheetCOV20260927
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicCanonicalNonescapeProducer20260927
open VPSP.N2PeriodicCanonicalNonescapeSymmetryGate20260927
open VPSP.N2PeriodicFullCertificateEquivariance20260927
open VPSP.N2PeriodicCanonicalZeroFibreTubeCriterion20260927
open VPSP.N1PeriodicUniformAlternativeForwardIFT20260927

noncomputable section

def alternativeSheetSource : Set Plane :=
  planeToPair ⁻¹' nonlinearSheetSource

def alternativeRootSource (r : ℝ) (n : ℤ) : Set Plane :=
  Metric.ball (pairToPlane (periodicIsolatedPoint n)) r

def alternativeSourceAtlas (r : ℝ) : Set Plane :=
  alternativeSheetSource ∪ ⋃ n : ℤ, alternativeRootSource r n

theorem isOpen_alternativeSourceAtlas (r : ℝ) :
    IsOpen (alternativeSourceAtlas r) := by
  unfold alternativeSourceAtlas alternativeSheetSource alternativeRootSource
  exact (nonlinearSheetSource_isOpen.preimage continuous_planeToPair).union
    (isOpen_iUnion fun _ => Metric.isOpen_ball)

/-- A small metric tube around every literal zero-fibre point is contained
in one of the replacement source charts. -/
theorem zeroFibreTube_subset_alternativeSourceAtlas
    {r : ℝ} (hr : 0 < r) (hrsmall : r ≤ 1 / 4) :
    periodicZeroFibreTube r ⊆ alternativeSourceAtlas r := by
  intro x hx
  change x ∈ ⋃ z ∈ periodicNSRSSkeleton.zeroFibre,
    Metric.ball z r at hx
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hz0, hball⟩ := Set.mem_iUnion.mp hz
  rw [periodicNSRSSkeleton.zeroFibre_eq_iUnion] at hz0
  obtain ⟨alpha, halpha⟩ := Set.mem_iUnion.mp hz0
  cases alpha with
  | inl u =>
      cases u
      have hy0 : (planeToPair z).2 = 0 := halpha
      have hcoord := abs_planeToPair_snd_le_norm (x - z)
      have hpair : (planeToPair (x - z)).2 = (planeToPair x).2 := by
        rw [← planeToPairLinear_apply, map_sub]
        simp only [planeToPairLinear_apply, Prod.snd_sub, hy0, sub_zero]
      rw [hpair] at hcoord
      have hy : |(planeToPair x).2| < r :=
        hcoord.trans_lt (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hball))
      have hsheet : x ∈ alternativeSheetSource := by
        change planeToPair x ∈ nonlinearSheetSource
        change |(planeToPair x).2| < 1 / 2
        exact hy.trans_le (by linarith)
      exact Or.inl hsheet
  | inr n =>
      have hz : z = pairToPlane (periodicIsolatedPoint n) := halpha
      rw [hz] at hball
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, hball⟩)

/-- For small common radii, every alternative root ball sits in its matching
explicit physical isolated box. This gives geometric ownership without a
least-grid tie-breaker. -/
theorem alternativeRootSource_subset_explicitIsolatedTube
    {r : ℝ} (hr : r ≤ 1 / 4) (n : ℤ) :
    alternativeRootSource r n ⊆
      planeToPair ⁻¹' periodicIsolatedTube n := by
  intro x hx
  have hdist : dist x (pairToPlane (periodicIsolatedPoint n)) < 1 / 4 :=
    (Metric.mem_ball.mp hx).trans_le hr
  have hnorm : ‖x - pairToPlane (periodicIsolatedPoint n)‖ < 1 / 4 := by
    simpa [dist_eq_norm] using hdist
  have hfirst := abs_planeToPair_fst_le_norm
    (x - pairToPlane (periodicIsolatedPoint n))
  have hsecond := abs_planeToPair_snd_le_norm
    (x - pairToPlane (periodicIsolatedPoint n))
  have hpair : planeToPair (x - pairToPlane (periodicIsolatedPoint n)) =
      ((planeToPair x).1 - (n : ℝ), (planeToPair x).2 - 1) := by
    rw [← planeToPairLinear_apply, map_sub]
    ext <;> simp [planeToPairLinear_apply, planeToPair_pairToPlane,
      periodicIsolatedPoint]
  rw [hpair] at hfirst hsecond
  have hs := (abs_lt.mp (hfirst.trans_lt hnorm))
  have hy := (abs_lt.mp (hsecond.trans_lt hnorm))
  simp only [Prod.fst, Prod.snd] at hs hy
  change planeToPair x ∈ periodicIsolatedTube n
  dsimp [periodicIsolatedTube, Set.mem_prod, Set.mem_Ioo]
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
    ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

/-- The alternative source cells are genuinely disjoint on the physical
plane: the explicit sheet strip misses every isolated root ball, and distinct
root balls are confined to disjoint explicit boxes. -/
theorem alternativeSheetSource_disjoint_rootSource
    {r : ℝ} (hr : r ≤ 1 / 4) (n : ℤ) :
    Disjoint alternativeSheetSource (alternativeRootSource r n) := by
  rw [Set.disjoint_left]
  intro x hsheet hroot
  have hbox := alternativeRootSource_subset_explicitIsolatedTube hr n hroot
  change |(planeToPair x).2| < 1 / 2 at hsheet
  change planeToPair x ∈ periodicIsolatedTube n at hbox
  have hylo : (1 / 2 : ℝ) < (planeToPair x).2 := hbox.2.1
  have hy : (planeToPair x).2 < 1 / 2 := (abs_lt.mp hsheet).2
  exact (not_lt_of_ge hylo.le) hy

theorem pairwise_disjoint_alternativeRootSource
    {r : ℝ} (hr : r ≤ 1 / 4) :
    Pairwise (Function.onFun Disjoint (alternativeRootSource r)) := by
  intro n m hnm
  change Disjoint (alternativeRootSource r n) (alternativeRootSource r m)
  rw [Set.disjoint_left]
  intro x hxn hxm
  have hn := alternativeRootSource_subset_explicitIsolatedTube hr n hxn
  have hm := alternativeRootSource_subset_explicitIsolatedTube hr m hxm
  exact Set.disjoint_left.mp (periodicIsolatedTube_disjoint hnm) hn hm

/-- For every chosen positive replacement root radius, the actual periodic
residual has one global threshold placing all low-residual points in the
alternative source atlas. -/
theorem alternativeSourceAtlas_uniform_nonescape
    {r : ℝ} (hr : 0 < r) (hrsmall : r ≤ 1 / 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Plane,
      ‖periodicNSRSSkeleton.residual x‖ < δ →
      x ∈ alternativeSourceAtlas r := by
  let U := periodicZeroFibreTube r
  have hzero : ∀ x ∈ periodicFundamentalCompactCore,
      periodicNSRSSkeleton.residual x = 0 → x ∈ U := by
    intro x _ hx
    exact zeroFibre_subset_periodicZeroFibreTube hr hx
  have hcont : Continuous periodicNSRSSkeleton.residual := by
    change Continuous (fun x => periodicPlaneForward x - periodicPlaneTarget)
    exact contDiff_periodicPlaneForward.continuous.sub continuous_const
  obtain ⟨δ0, hδ0, hgap⟩ := compact_core_residual_gap
    periodicFundamentalCompactCore U periodicNSRSSkeleton.residual
    isCompact_periodicFundamentalCompactCore
    (isOpen_periodicZeroFibreTube r) hcont hzero
  refine ⟨min δ0 (1 / 8), lt_min hδ0 (by norm_num), ?_⟩
  intro x hx
  have hxδ : ‖periodicNSRSSkeleton.residual x‖ < δ0 :=
    lt_of_lt_of_le hx (min_le_left _ _)
  have hxsmall : ‖periodicNSRSSkeleton.residual x‖ < 1 / 8 :=
    lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨k, hk⟩ := small_residual_two_shift_mem_compact_core x hxsmall
  have hshift : periodicPlaneTwoShift k x ∈ U :=
    hgap (periodicPlaneTwoShift k x) hk
      (by simpa only [periodicNSRSSkeleton_residual_two_shift] using hxδ)
  exact zeroFibreTube_subset_alternativeSourceAtlas hr hrsmall
    (periodicZeroFibreTube_two_shift_back r k x hshift)

/-- Exact two-dimensional physical change of variables on every measurable
subcell of a common-radius replacement root source. This is a genuine COV
identity for the nonlinear periodic forward map, valid for arbitrary output
tests and hence at each positive noise scale. -/
theorem alternativeRootSource_uniform_physical_COV :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℤ) (B : Set (ℝ × ℝ)),
      MeasurableSet B →
      B ⊆ pairToPlane ⁻¹' alternativeRootSource r n →
      ∀ g : ℝ × ℝ → ℝ,
        (∫ w in periodicMixedForward '' B, g w ∂volume) =
          ∫ p in B, |(periodicMixedForwardDerivative p).det| *
            g (periodicMixedForward p) ∂volume := by
  obtain ⟨r, hr, hinj⟩ :=
    uniform_isolated_replacement_forward_injOn
  refine ⟨r, hr, ?_⟩
  intro n B hB hsub g
  have hpairInj : Set.InjOn periodicMixedForward B := by
    intro p hp q hq heq
    have hplaneEq : periodicPlaneForward (pairToPlane p) =
        periodicPlaneForward (pairToPlane q) := by
      change pairToPlane (periodicMixedForward p) =
        pairToPlane (periodicMixedForward q)
      exact congrArg pairToPlane heq
    have hpq := hinj n (hsub hp) (hsub hq) hplaneEq
    have hcoords := congrArg planeToPair hpq
    simpa only [planeToPair_pairToPlane] using hcoords
  exact VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
    periodicMixedForward periodicMixedForwardDerivative B hB
    (fun p _ => (hasFDerivAt_periodicMixedForward p).hasFDerivWithinAt)
    hpairInj g

/-- Specialization to the actual finite-noise Gaussian likelihood in
residual/output coordinates. The physical Jacobian remains visible. -/
theorem alternativeRootSource_uniform_finiteNoiseGaussian_COV :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℤ) (B : Set (ℝ × ℝ)),
      MeasurableSet B →
      B ⊆ pairToPlane ⁻¹' alternativeRootSource r n →
      ∀ epsilon : ℝ,
        (∫ w in periodicMixedForward '' B,
          Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / (2 * epsilon ^ 2)) ∂volume) =
          ∫ p in B, |(periodicMixedForwardDerivative p).det| *
            Real.exp (-((periodicMixedForward p).1 ^ 2 +
              (periodicMixedForward p).2 ^ 2) / (2 * epsilon ^ 2)) ∂volume := by
  obtain ⟨r, hr, hCOV⟩ := alternativeRootSource_uniform_physical_COV
  refine ⟨r, hr, ?_⟩
  intro n B hB hsub epsilon
  exact hCOV n B hB hsub
    (fun w => Real.exp (-(w.1 ^ 2 + w.2 ^ 2) / (2 * epsilon ^ 2)))

/-- One and the same constructive replacement atlas has global low-residual
coverage and exact nonlinear physical COV on all its measurable isolated
subcells. No original selected canonical source appears in the conclusion. -/
theorem alternativeSourceAtlas_uniform_nonescape_and_physical_COV :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
      (∀ x : Plane, ‖periodicNSRSSkeleton.residual x‖ < δ →
        x ∈ alternativeSourceAtlas r) ∧
      (∀ (n : ℤ) (B : Set (ℝ × ℝ)),
        MeasurableSet B →
        B ⊆ pairToPlane ⁻¹' alternativeRootSource r n →
        ∀ g : ℝ × ℝ → ℝ,
          (∫ w in periodicMixedForward '' B, g w ∂volume) =
            ∫ p in B, |(periodicMixedForwardDerivative p).det| *
              g (periodicMixedForward p) ∂volume) := by
  obtain ⟨r0, hr0, hCOV⟩ := alternativeRootSource_uniform_physical_COV
  let r := min r0 (1 / 4)
  have hr : 0 < r := lt_min hr0 (by norm_num)
  have hrsmall : r ≤ 1 / 4 := min_le_right _ _
  obtain ⟨δ, hδ, hcover⟩ := alternativeSourceAtlas_uniform_nonescape hr hrsmall
  refine ⟨r, δ, hr, hδ, hcover, ?_⟩
  intro n B hB hsub g
  apply hCOV n B hB
  intro p hp
  exact Metric.ball_subset_ball (min_le_left r0 (1 / 4)) (hsub hp)

#print axioms zeroFibreTube_subset_alternativeSourceAtlas
#print axioms alternativeRootSource_subset_explicitIsolatedTube
#print axioms alternativeSheetSource_disjoint_rootSource
#print axioms pairwise_disjoint_alternativeRootSource
#print axioms alternativeSourceAtlas_uniform_nonescape
#print axioms alternativeRootSource_uniform_physical_COV
#print axioms alternativeRootSource_uniform_finiteNoiseGaussian_COV
#print axioms alternativeSourceAtlas_uniform_nonescape_and_physical_COV

end
end VPSP.N2PeriodicEquivariantAlternativeAtlas20260927
