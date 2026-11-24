import Research.NoiseSelectedRectification.N1AffineIntegrableSeparableEnvelope20260924
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fixed-centre affine full-cylinder exhaustion

The literal physical cylinders obtained by bounding only the normal chart
coordinate exhaust the complete physical plane as the real radius tends to
positive infinity.  The physical integrand remains the translated raw weight
`affineExplicitFibrewisePhysicalWeight q`; exact measure-preserving COV gives
its finite full-plane mass and hence vanishing mass on the cylinder tails.
-/

namespace VPSP.N1AffineFixedCentreFullCylinderExhaustion20260924

open Filter Set MeasureTheory Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineCoupledNormalEnvelope20260923
open VPSP.G2_2FrozenHaarGaussianDensityMatch20260923
open VPSP.N1AffineExplicitFibrewisePhysicalReassembly20260924
open VPSP.N1AffineExplicitFibrewiseLocalMass20260924
open VPSP.N1AffineIntegrableSeparableEnvelope20260924

noncomputable section

abbrev Plane := NSRSAmbient 2

/-- The exact fixed-centre physical cylinder with normal chart coordinate in
`[-R,R]` and unrestricted tangent coordinate. -/
def affineFixedCentreFullCylinder
    (q : affineSheetPlaneStratum ()) (R : ℝ) : Set Plane :=
  affineExplicitProductChart q ⁻¹'
    (Set.Icc (-R) R ×ˢ (Set.univ : Set ℝ))

theorem measurableSet_affineFixedCentreFullCylinder
    (q : affineSheetPlaneStratum ()) (R : ℝ) :
    MeasurableSet (affineFixedCentreFullCylinder q R) := by
  unfold affineFixedCentreFullCylinder
  exact (measurableSet_Icc.prod MeasurableSet.univ).preimage
    (continuous_affineExplicitProductChart q).measurable

theorem monotone_affineFixedCentreFullCylinder
    (q : affineSheetPlaneStratum ()) :
    Monotone (affineFixedCentreFullCylinder q) := by
  intro R S hRS z hz
  simp only [affineFixedCentreFullCylinder, Set.mem_preimage, Set.mem_prod,
    Set.mem_Icc, Set.mem_univ, and_true] at hz ⊢
  exact ⟨(neg_le_neg hRS).trans hz.1, hz.2.trans hRS⟩

/-- Natural-radius specialization used by continuity from below. -/
def affineFixedCentreFullCylinderNat
    (q : affineSheetPlaneStratum ()) (n : ℕ) : Set Plane :=
  affineFixedCentreFullCylinder q (n : ℝ)

theorem measurableSet_affineFixedCentreFullCylinderNat
    (q : affineSheetPlaneStratum ()) (n : ℕ) :
    MeasurableSet (affineFixedCentreFullCylinderNat q n) :=
  measurableSet_affineFixedCentreFullCylinder q n

theorem monotone_affineFixedCentreFullCylinderNat
    (q : affineSheetPlaneStratum ()) :
    Monotone (affineFixedCentreFullCylinderNat q) := by
  intro m n hmn
  exact monotone_affineFixedCentreFullCylinder q (by exact_mod_cast hmn)

theorem iUnion_affineFixedCentreFullCylinderNat
    (q : affineSheetPlaneStratum ()) :
    ⋃ n : ℕ, affineFixedCentreFullCylinderNat q n = Set.univ := by
  apply eq_univ_of_forall
  intro z
  rcases exists_nat_ge |(affineExplicitProductChart q z).1| with ⟨n, hn⟩
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  simp only [affineFixedCentreFullCylinderNat, affineFixedCentreFullCylinder,
    Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
  exact ⟨(neg_le_neg hn).trans (neg_abs_le _),
    (le_abs_self _).trans hn⟩

/-- The literal translated-raw physical measure used only to expose the
standard continuity-from-below API. -/
def affineExplicitFibrewisePhysicalRawMeasure
    (q : affineSheetPlaneStratum ()) : Measure Plane :=
  volume.withDensity (affineExplicitFibrewisePhysicalWeight q)

/-- Natural-window raw masses converge by measure continuity from below. -/
theorem tendsto_affineExplicitFibrewisePhysicalRawMeasure_cylinderNat
    (q : affineSheetPlaneStratum ()) :
    Tendsto
      (fun n : ℕ => affineExplicitFibrewisePhysicalRawMeasure q
        (affineFixedCentreFullCylinderNat q n)) atTop
      (𝓝 (affineExplicitFibrewisePhysicalRawMeasure q Set.univ)) := by
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop
    (μ := affineExplicitFibrewisePhysicalRawMeasure q)
    (monotone_affineFixedCentreFullCylinderNat q)
  rw [iUnion_affineFixedCentreFullCylinderNat q] at hlim
  exact hlim

/-- The real-radius cylinders form an almost-everywhere cover of the physical
plane.  In fact the membership statement holds at every physical point. -/
theorem aecover_affineFixedCentreFullCylinder
    (q : affineSheetPlaneStratum ()) :
    AECover (volume : Measure Plane) atTop
      (affineFixedCentreFullCylinder q) := by
  refine ⟨?_, measurableSet_affineFixedCentreFullCylinder q⟩
  filter_upwards with z
  filter_upwards [Ici_mem_atTop |(affineExplicitProductChart q z).1|]
    with R hR
  simp only [affineFixedCentreFullCylinder, Set.mem_preimage, Set.mem_prod,
    Set.mem_Icc, Set.mem_univ, and_true]
  exact ⟨(neg_le_neg hR).trans (neg_abs_le _),
    (le_abs_self _).trans hR⟩

/-- Exact full-plane COV for the literal translated physical weight. -/
theorem lintegral_affineExplicitFibrewisePhysicalWeight_fullPlane_eq_coordinate
    (q : affineSheetPlaneStratum ()) :
    (∫⁻ z : Plane, affineExplicitFibrewisePhysicalWeight q z ∂volume) =
      ∫⁻ p : ℝ × ℝ, affineCoupledDensity p.1 p.2
        ∂((volume : Measure ℝ).prod volume) := by
  have hcomp := (measurePreserving_affineExplicitProductChartInv q).lintegral_comp
    (measurable_affineExplicitFibrewisePhysicalWeight q)
  rw [← hcomp]
  apply lintegral_congr
  intro p
  unfold affineExplicitFibrewisePhysicalWeight
  rw [affineExplicitProductChart_rightInverse q p]

theorem lintegral_affineExplicitFibrewisePhysicalWeight_fullPlane_lt_top
    (q : affineSheetPlaneStratum ()) :
    (∫⁻ z : Plane, affineExplicitFibrewisePhysicalWeight q z ∂volume) < ∞ := by
  rw [lintegral_affineExplicitFibrewisePhysicalWeight_fullPlane_eq_coordinate]
  exact lintegral_affineCoupledDensity_fullPlane_lt_top

/-- Exact real-radius exhaustion of the literal fixed-centre physical mass. -/
theorem tendsto_lintegral_affineFixedCentreFullCylinder
    (q : affineSheetPlaneStratum ()) :
    Tendsto
      (fun R : ℝ => ∫⁻ z in affineExplicitProductChart q ⁻¹'
          (Set.Icc (-R) R ×ˢ (Set.univ : Set ℝ)),
        affineExplicitFibrewisePhysicalWeight q z ∂volume)
      atTop
      (𝓝 (∫⁻ z : Plane,
        affineExplicitFibrewisePhysicalWeight q z ∂volume)) := by
  simpa only [affineFixedCentreFullCylinder] using
    (aecover_affineFixedCentreFullCylinder q).lintegral_tendsto_of_countably_generated
      (measurable_affineExplicitFibrewisePhysicalWeight q).aemeasurable

/-- The complementary physical tail has vanishing translated-raw mass as the
normal radius tends to positive infinity. -/
theorem tendsto_lintegral_affineFixedCentreFullCylinder_compl_zero
    (q : affineSheetPlaneStratum ()) :
    Tendsto
      (fun R : ℝ => ∫⁻ z in (affineExplicitProductChart q ⁻¹'
          (Set.Icc (-R) R ×ˢ (Set.univ : Set ℝ)))ᶜ,
        affineExplicitFibrewisePhysicalWeight q z ∂volume)
      atTop (𝓝 0) := by
  let total : ℝ≥0∞ :=
    ∫⁻ z : Plane, affineExplicitFibrewisePhysicalWeight q z ∂volume
  let inside : ℝ → ℝ≥0∞ := fun R =>
    ∫⁻ z in affineFixedCentreFullCylinder q R,
      affineExplicitFibrewisePhysicalWeight q z ∂volume
  have htotal : total ≠ ∞ := by
    simpa only [total] using
      (ne_of_lt (lintegral_affineExplicitFibrewisePhysicalWeight_fullPlane_lt_top q))
  have hinside_le : ∀ R, inside R ≤ total := by
    intro R
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hinside_ne : ∀ R, inside R ≠ ∞ := fun R =>
    ne_top_of_le_ne_top htotal (hinside_le R)
  have hinside_tendsto : Tendsto inside atTop (𝓝 total) := by
    simpa only [inside, total, affineFixedCentreFullCylinder] using
      tendsto_lintegral_affineFixedCentreFullCylinder q
  have hsub : Tendsto (fun R => total - inside R) atTop (𝓝 0) :=
    (ENNReal.tendsto_const_sub_nhds_zero_iff htotal hinside_le).2 hinside_tendsto
  rw [show (fun R : ℝ => ∫⁻ z in (affineExplicitProductChart q ⁻¹'
      (Set.Icc (-R) R ×ˢ (Set.univ : Set ℝ)))ᶜ,
      affineExplicitFibrewisePhysicalWeight q z ∂volume) =
      fun R => total - inside R by
    funext R
    exact setLIntegral_compl
      (measurableSet_affineFixedCentreFullCylinder q R) (hinside_ne R)]
  exact hsub

end
end VPSP.N1AffineFixedCentreFullCylinderExhaustion20260924

#print axioms VPSP.N1AffineFixedCentreFullCylinderExhaustion20260924.lintegral_affineExplicitFibrewisePhysicalWeight_fullPlane_eq_coordinate
#print axioms VPSP.N1AffineFixedCentreFullCylinderExhaustion20260924.tendsto_affineExplicitFibrewisePhysicalRawMeasure_cylinderNat
#print axioms VPSP.N1AffineFixedCentreFullCylinderExhaustion20260924.tendsto_lintegral_affineFixedCentreFullCylinder
#print axioms VPSP.N1AffineFixedCentreFullCylinderExhaustion20260924.tendsto_lintegral_affineFixedCentreFullCylinder_compl_zero
