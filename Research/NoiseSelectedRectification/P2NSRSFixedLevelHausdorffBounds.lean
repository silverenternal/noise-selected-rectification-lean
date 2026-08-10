import Research.NoiseSelectedRectification.P2NSRSFixedLevelSlice

/-!
# Fixed-level Hausdorff mass bounds before the nonlinear area identity

Mathlib does not currently expose the nonlinear fixed-level Euclidean area
formula required for the exact NSR-S `dH / J` density.  It does, however,
provide the Lipschitz Hausdorff-image inequality.  This file transfers the
upper inequality to the project's *Euclidean-normalized* Hausdorff convention
and derives a raw-Hausdorff lower inequality by constructing the actual
restricted inverse on an image.

The result is deliberately an inequality package.  It certifies finite,
nondegenerate local Hausdorff mass and the correct upper normalization for
later tightness/dominance work; it is not a surrogate coarea theorem and does
not identify an area density.
-/

namespace VPSP.P2NSRSFixedLevelHausdorffBounds

open Filter MeasureTheory Module Set Topology
open scoped ENNReal MeasureTheory NNReal
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedLevelSlice
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- The inverse selected from an injective restriction.  It is deliberately
defined on the ambient codomain only so that Mathlib's `LipschitzOnWith`
Hausdorff theorem can be applied to the literal image; its value off that
image is irrelevant and is never used as a chart extension. -/
noncomputable def selectedInverseOnImage
    {E F : Type*} [Zero E] (f : E → F) (s : Set E) (y : F) : E :=
  by
    classical
    exact if hy : y ∈ f '' s then Classical.choose hy else 0

/-- On the actual image, the selected inverse recovers the unique point of
the original restricted domain. -/
theorem selectedInverseOnImage_apply_image
    {E F : Type*} [Zero E] (f : E → F) (s : Set E)
    (hinj : Set.InjOn f s) {u : E} (hu : u ∈ s) :
    selectedInverseOnImage f s (f u) = u := by
  unfold selectedInverseOnImage
  let hmem : f u ∈ f '' s := ⟨u, hu, rfl⟩
  rw [dif_pos hmem]
  apply hinj (Classical.choose_spec hmem).1 hu
  exact Classical.choose_spec hmem |>.2

/-- A positive lower secant bound makes the selected inverse Lipschitz on the
literal image.  This proves only a restriction-level fact; it does not extend
the inverse chart beyond its verified image. -/
theorem lipschitzOnWith_selectedInverseOnImage_of_lower_secant
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (s : Set E) (c : ℝ) (hc : 0 < c)
    (hlower : ∀ u ∈ s, ∀ v ∈ s, c * ‖u - v‖ ≤ ‖f u - f v‖) :
    LipschitzOnWith (Real.toNNReal c⁻¹) (selectedInverseOnImage f s) (f '' s) := by
  have hinj : Set.InjOn f s := by
    intro u hu v hv huv
    have hle : c * ‖u - v‖ ≤ 0 := by
      simpa [sub_eq_zero.mpr huv] using hlower u hu v hv
    have hmul : c * ‖u - v‖ = 0 := le_antisymm hle
      (mul_nonneg hc.le (norm_nonneg _))
    have hnorm : ‖u - v‖ = 0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hc)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  rcases hy with ⟨u, hu, rfl⟩
  rcases hz with ⟨v, hv, rfl⟩
  rw [selectedInverseOnImage_apply_image f s hinj hu,
    selectedInverseOnImage_apply_image f s hinj hv,
    dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le)]
  calc
    ‖u - v‖ = c⁻¹ * (c * ‖u - v‖) := by
      field_simp [ne_of_gt hc]
    _ ≤ c⁻¹ * ‖f u - f v‖ :=
      mul_le_mul_of_nonneg_left (hlower u hu v hv) (inv_nonneg.mpr hc.le)

/-- The image selected by the restricted inverse is exactly the original
cell.  This equality is what lets the image-measure inequality become a
lower Hausdorff-mass bound rather than an estimate for a proxy set. -/
theorem selectedInverseOnImage_image_image
    {E F : Type*} [Zero E] (f : E → F) (s : Set E)
    (hinj : Set.InjOn f s) :
    selectedInverseOnImage f s '' (f '' s) = s := by
  ext u
  constructor
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    rw [selectedInverseOnImage_apply_image f s hinj hv]
    exact hv
  · intro hu
    refine ⟨f u, ⟨u, hu, rfl⟩, ?_⟩
    exact selectedInverseOnImage_apply_image f s hinj hu

/-- A two-sided metric cell provides the missing safe lower Hausdorff-mass
bound.  This is obtained by applying the ordinary Lipschitz image inequality
to the *actual restricted inverse* on the actual image.  It is a quantitative
bi-Lipschitz estimate, not the nonlinear area formula: it does not identify
the metric-Jacobian density or replace A3's exact equality. -/
theorem hausdorffMeasure_domain_le_image_of_lower_secant
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (f : E → F) (s : Set E) (c : ℝ) (hc : 0 < c)
    (hinj : Set.InjOn f s)
    (hlower : ∀ u ∈ s, ∀ v ∈ s, c * ‖u - v‖ ≤ ‖f u - f v‖)
    {n : ℝ} (hn : 0 ≤ n) :
    μH[n] s ≤ (Real.toNNReal c⁻¹ : ℝ≥0∞) ^ n * μH[n] (f '' s) := by
  have hLip := lipschitzOnWith_selectedInverseOnImage_of_lower_secant f s c hc hlower
  have hmass := hLip.hausdorffMeasure_image_le hn
  rw [selectedInverseOnImage_image_image f s hinj] at hmass
  exact hmass

/-- The same restricted-inverse argument in the project's Euclidean-normalized
Hausdorff convention.  The normalization scalar is transported explicitly;
this is still a bi-Lipschitz mass inequality, not an area formula. -/
theorem euclideanHausdorffMeasure_domain_le_image_of_lower_secant
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (f : E → F) (s : Set E) (c : ℝ) (hc : 0 < c)
    (hinj : Set.InjOn f s)
    (hlower : ∀ u ∈ s, ∀ v ∈ s, c * ‖u - v‖ ≤ ‖f u - f v‖)
    (n : ℕ) :
    Measure.euclideanHausdorffMeasure n s ≤
      (Real.toNNReal c⁻¹ : ℝ≥0∞) ^ (n : ℝ) *
        Measure.euclideanHausdorffMeasure n (f '' s) := by
  have hraw := hausdorffMeasure_domain_le_image_of_lower_secant
    f s c hc hinj hlower (n := (n : ℝ)) (by positivity)
  rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def]
  simp only [Measure.smul_apply]
  calc
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
        μH[(n : ℝ)] s ≤
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
        ((Real.toNNReal c⁻¹ : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] (f '' s)) := by
          gcongr
    _ = (Real.toNNReal c⁻¹ : ℝ≥0∞) ^ (n : ℝ) *
        (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
          μH[(n : ℝ)] (f '' s)) := by ac_rfl

/-- The preceding generic inverse-image argument on the real NSR-S fixed
slice.  The lower secant factor is kept explicit because it is supplied by
the strict derivative metric cell, independently of the tangential
metric-Jacobian window. -/
theorem hausdorffMeasure_inverseTangentSlice_domain_le_image_of_lower_secant
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (c : ℝ) (hc : 0 < c)
    (hinj : Set.InjOn (inverseTangentSlice data hclean x) cell)
    (hlower : ∀ u ∈ cell, ∀ v ∈ cell,
      c * ‖u - v‖ ≤ ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖) :
    μH[(finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ)] cell ≤
      (Real.toNNReal c⁻¹ : ℝ≥0∞) ^
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
        μH[(finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ)]
          ((inverseTangentSlice data hclean x) '' cell) := by
  exact hausdorffMeasure_domain_le_image_of_lower_secant
    (inverseTangentSlice data hclean x) cell c hc hinj hlower (by positivity)

/-- The fixed-slice lower mass bound in the same Euclidean-normalized
Hausdorff convention as the existing upper bound.  This merely transfers the
normalization through the verified restricted inverse; no metric-Jacobian
integration is inferred. -/
theorem euclideanHausdorffMeasure_inverseTangentSlice_domain_le_image_of_lower_secant
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (c : ℝ) (hc : 0 < c)
    (hinj : Set.InjOn (inverseTangentSlice data hclean x) cell)
    (hlower : ∀ u ∈ cell, ∀ v ∈ cell,
      c * ‖u - v‖ ≤ ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖) :
    Measure.euclideanHausdorffMeasure
        (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) cell ≤
      (Real.toNNReal c⁻¹ : ℝ≥0∞) ^
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
        Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
          ((inverseTangentSlice data hclean x) '' cell) := by
  exact euclideanHausdorffMeasure_domain_le_image_of_lower_secant
    (inverseTangentSlice data hclean x) cell c hc hinj hlower
      (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)

/-- A Lipschitz restriction of the actual fixed-level inverse slice controls
the Euclidean Hausdorff mass of its image by the corresponding intrinsic
tangent-space volume.  The proof first invokes Mathlib's raw Hausdorff
inequality and then carries its scalar normalization through explicitly, so
the statement cannot silently change the project's Hausdorff convention. -/
theorem euclideanHausdorffMeasure_inverseTangentSlice_image_le_of_lipschitz
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (K : ℝ≥0)
    (cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hlip : LipschitzOnWith K (inverseTangentSlice data hclean x) cell) :
    Measure.euclideanHausdorffMeasure
        (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
        ((inverseTangentSlice data hclean x) '' cell) ≤
      (K : ℝ≥0∞) ^
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
        Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) cell := by
  let tangent := (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker
  let n := finrank ℝ tangent
  have hraw := hlip.hausdorffMeasure_image_le (d := (n : ℝ)) (by positivity)
  change Measure.euclideanHausdorffMeasure n ((inverseTangentSlice data hclean x) '' cell) ≤
    (K : ℝ≥0∞) ^ (n : ℝ) * Measure.euclideanHausdorffMeasure n cell
  rw [Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def]
  simp only [Measure.smul_apply]
  calc
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
        μH[(n : ℝ)] ((inverseTangentSlice data hclean x) '' cell) ≤
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
        ((K : ℝ≥0∞) ^ (n : ℝ) * μH[(n : ℝ)] cell) := by
          gcongr
    _ = (K : ℝ≥0∞) ^ (n : ℝ) *
        (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[(n : ℝ)] *
          μH[(n : ℝ)] cell) := by ac_rfl

/-- The certified NSR-S metric cell yields an honest two-sided local raw
Hausdorff-mass sandwich in one and the same physical slice.  The constants
come respectively from the lower and upper secant estimates, so they do not
silently reuse the ambient square determinant or the normal Gram.  This is
the strongest fixed-level mass statement available before the exact nonlinear
area formula: the metric-Jacobian window remains visible in the construction
but is not falsely integrated here. -/
theorem exists_compact_borel_inverseTangentSlice_twoSidedRawHausdorff_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      IsCompact cell ∧ MeasurableSet cell ∧
      Set.InjOn (inverseTangentSlice data hclean x) cell ∧
      (∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      μH[(finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ)] cell ≤
        (Real.toNNReal (1 - delta)⁻¹ : ℝ≥0∞) ^
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
          μH[(finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ)]
            ((inverseTangentSlice data hclean x) '' cell) ∧
      μH[(finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ)]
          ((inverseTangentSlice data hclean x) '' cell) ≤
        (Real.toNNReal (1 + delta) : ℝ≥0∞) ^
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
          μH[(finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ)] cell := by
  rcases exists_compact_borel_inverseTangentSlice_biLipschitz_area_cell
      data hclean howner alpha hx target_to_ambient delta hdelta hdelta_lt_one with
    ⟨_K, cell, hcompact, hmeas, _hlip, hinj, howned, hlower_pos, _hjac_pos,
      hsec_lower, hsec_upper, _hjac_window⟩
  have hupper_lip : LipschitzOnWith (Real.toNNReal (1 + delta))
      (inverseTangentSlice data hclean x) cell := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal (1 + delta) (by linarith : 0 ≤ 1 + delta)]
    exact hsec_upper u hu v hv
  have hupper_mass := hupper_lip.hausdorffMeasure_image_le
    (d := (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ))
    (by positivity)
  exact ⟨cell, hcompact, hmeas, hinj, howned,
    hausdorffMeasure_inverseTangentSlice_domain_le_image_of_lower_secant
      data hclean x cell (1 - delta) hlower_pos hinj hsec_lower,
    hupper_mass⟩

/-- A single derived owned slice cell has a two-sided mass sandwich in the
project's Euclidean-Hausdorff convention.  Both sides use the exact same
explicit Borel structure, physical cell, and inverse slice.  This settles a
normalization/interface gap only; it does not integrate the metric Jacobian
and is not a substitute for the nonlinear area formula in A3. -/
theorem exists_compact_borel_inverseTangentSlice_twoSidedEuclideanHausdorff_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      IsCompact cell ∧ MeasurableSet cell ∧
      Set.InjOn (inverseTangentSlice data hclean x) cell ∧
      (∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) cell ≤
        (Real.toNNReal (1 - delta)⁻¹ : ℝ≥0∞) ^
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
          Measure.euclideanHausdorffMeasure
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
            ((inverseTangentSlice data hclean x) '' cell) ∧
      Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
          ((inverseTangentSlice data hclean x) '' cell) ≤
        (Real.toNNReal (1 + delta) : ℝ≥0∞) ^
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
          Measure.euclideanHausdorffMeasure
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) cell := by
  rcases exists_compact_borel_inverseTangentSlice_biLipschitz_area_cell
      data hclean howner alpha hx target_to_ambient delta hdelta hdelta_lt_one with
    ⟨_K, cell, hcompact, hmeas, _hlip, hinj, howned, hlower_pos, _hjac_pos,
      hsec_lower, hsec_upper, _hjac_window⟩
  have hupper_lip : LipschitzOnWith (Real.toNNReal (1 + delta))
      (inverseTangentSlice data hclean x) cell := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal (1 + delta) (by linarith : 0 ≤ 1 + delta)]
    exact hsec_upper u hu v hv
  refine ⟨cell, hcompact, hmeas, hinj, howned,
    euclideanHausdorffMeasure_inverseTangentSlice_domain_le_image_of_lower_secant
      data hclean x cell (1 - delta) hlower_pos hinj hsec_lower,
    euclideanHausdorffMeasure_inverseTangentSlice_image_le_of_lipschitz
      data hclean x (Real.toNNReal (1 + delta)) cell hupper_lip⟩

/-- A fixed-level **area-squeeze** package on one literal owned cell.  It
does not invoke the nonlinear area formula.  Instead it keeps, on the same
compact Borel cell, all three quantities needed for a later `delta → 0`
argument: the genuine rectangular metric-Jacobian window, the two-sided
secant comparison, and the project-normalized Hausdorff mass sandwich.  This
is deliberately stronger than retaining these certificates in separate
existential theorems, but deliberately weaker than asserting an unproved
Hausdorff integral identity. -/
theorem exists_compact_borel_inverseTangentSlice_areaSqueeze_cell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt_one : delta < 1) :
    ∃ cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker,
      IsCompact cell ∧ MeasurableSet cell ∧
      Set.InjOn (inverseTangentSlice data hclean x) cell ∧
      (∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha) ∧
      (∀ u ∈ cell, 0 < inverseTangentSliceMetricJacobian data hclean x u) ∧
      (∀ u ∈ cell,
        |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta) ∧
      ContinuousOn (inverseTangentSliceMetricJacobian data hclean x) cell ∧
      (∀ u ∈ cell, ∀ v ∈ cell,
        (1 - delta) * ‖u - v‖ ≤
          ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖) ∧
      (∀ u ∈ cell, ∀ v ∈ cell,
        ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖ ≤
          (1 + delta) * ‖u - v‖) ∧
      Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) cell ≤
        (Real.toNNReal (1 - delta)⁻¹ : ℝ≥0∞) ^
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
          Measure.euclideanHausdorffMeasure
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
            ((inverseTangentSlice data hclean x) '' cell) ∧
      Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
          ((inverseTangentSlice data hclean x) '' cell) ≤
        (Real.toNNReal (1 + delta) : ℝ≥0∞) ^
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker : ℝ) *
          Measure.euclideanHausdorffMeasure
            (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) cell := by
  rcases exists_compact_borel_inverseTangentSlice_biLipschitz_area_cell
      data hclean howner alpha hx target_to_ambient delta hdelta hdelta_lt_one with
    ⟨_K, metric_cell, hcompact, hmeas, _hlip, hinj, howned, hlower_pos, hjac_pos,
      hsec_lower, hsec_upper, hjac_window⟩
  rcases exists_owned_closedBall_inverseTangentSliceMetricJacobian_continuous_window
      data hclean howner alpha hx target_to_ambient delta hdelta with
    ⟨r, hr, hwindow, hcontinuous⟩
  let base := (P1CleanStratumLocalGeometry.rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x x).2
  let jacobian_cell := Metric.closedBall base r
  let cell := metric_cell ∩ jacobian_cell
  have hcompact_cell : IsCompact cell :=
    hcompact.inter (isCompact_closedBall _ _)
  have hmeas_cell : MeasurableSet cell :=
    hmeas.inter Metric.isClosed_closedBall.measurableSet
  have hinj_cell : Set.InjOn (inverseTangentSlice data hclean x) cell :=
    hinj.mono Set.inter_subset_left
  have howned_cell : ∀ u ∈ cell, inverseTangentSlice data hclean x u ∈ data.stratum alpha := by
    intro u hu
    exact howned u hu.1
  have hjac_pos_cell : ∀ u ∈ cell, 0 < inverseTangentSliceMetricJacobian data hclean x u := by
    intro u hu
    exact hjac_pos u hu.1
  have hjac_window_cell : ∀ u ∈ cell,
      |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta := by
    intro u hu
    exact hwindow u hu.2 |>.2
  have hcontinuous_cell : ContinuousOn (inverseTangentSliceMetricJacobian data hclean x) cell :=
    hcontinuous.mono Set.inter_subset_right
  have hsec_lower_cell : ∀ u ∈ cell, ∀ v ∈ cell,
      (1 - delta) * ‖u - v‖ ≤
        ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖ := by
    intro u hu v hv
    exact hsec_lower u hu.1 v hv.1
  have hsec_upper_cell : ∀ u ∈ cell, ∀ v ∈ cell,
      ‖inverseTangentSlice data hclean x u - inverseTangentSlice data hclean x v‖ ≤
        (1 + delta) * ‖u - v‖ := by
    intro u hu v hv
    exact hsec_upper u hu.1 v hv.1
  have hupper_lip : LipschitzOnWith (Real.toNNReal (1 + delta))
      (inverseTangentSlice data hclean x) cell := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    rw [dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal (1 + delta) (by linarith : 0 ≤ 1 + delta)]
    exact hsec_upper_cell u hu v hv
  refine ⟨cell, hcompact_cell, hmeas_cell, hinj_cell, howned_cell, hjac_pos_cell,
    hjac_window_cell, hcontinuous_cell, hsec_lower_cell, hsec_upper_cell, ?_, ?_⟩
  · exact euclideanHausdorffMeasure_inverseTangentSlice_domain_le_image_of_lower_secant
      data hclean x cell (1 - delta) hlower_pos hinj_cell hsec_lower_cell
  · exact euclideanHausdorffMeasure_inverseTangentSlice_image_le_of_lipschitz
      data hclean x (Real.toNNReal (1 + delta)) cell hupper_lip

/-- The metric-Jacobian integrand used in the fixed-level area formula is
actually measurable for the restricted project Hausdorff measure whenever it
is continuous on the selected Borel cell.  This is stated separately from the
area theorem: it closes the analytic side condition without asserting any
Jacobian identity. -/
theorem aemeasurable_inverseTangentSliceMetricJacobian_of_continuousOn
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    {x : NSRSAmbient d}
    (cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hmeas : MeasurableSet cell)
    (hcontinuous : ContinuousOn (inverseTangentSliceMetricJacobian data hclean x) cell) :
    AEMeasurable
      (fun u => ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x u))
      ((Measure.euclideanHausdorffMeasure
        (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)).restrict
          cell) :=
  (hcontinuous.aemeasurable hmeas).ennreal_ofReal

/-- A same-cell Jacobian window gives the exact integral squeeze needed by
the `delta → 0` stage of the injective area-formula argument.  This remains
only an inequality: the nonlinear equality between image Hausdorff mass and
this integral is the external A3 theorem, deliberately not manufactured in
Lean. -/
theorem setLIntegral_inverseTangentSliceMetricJacobian_squeeze_of_window
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    {x : NSRSAmbient d}
    (cell : Set (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hmeas : MeasurableSet cell)
    (delta : ℝ)
    (hwindow : ∀ u ∈ cell,
      |inverseTangentSliceMetricJacobian data hclean x u - 1| < delta) :
    (ENNReal.ofReal (1 - delta)) *
        Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) cell ≤
      ∫⁻ u in cell, ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x u) ∂
        Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ∧
    (∫⁻ u in cell, ENNReal.ofReal (inverseTangentSliceMetricJacobian data hclean x u) ∂
        Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)) ≤
      (ENNReal.ofReal (1 + delta)) *
        Measure.euclideanHausdorffMeasure
          (finrank ℝ (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) cell := by
  constructor
  · rw [← MeasureTheory.setLIntegral_const]
    apply MeasureTheory.lintegral_mono_ae
    filter_upwards [MeasureTheory.ae_restrict_mem hmeas] with u hu
    apply ENNReal.ofReal_le_ofReal
    exact (inverseTangentSliceMetricJacobian_bounds_of_window
      data hclean x u delta (hwindow u hu)).1.le
  · rw [← MeasureTheory.setLIntegral_const]
    apply MeasureTheory.lintegral_mono_ae
    filter_upwards [MeasureTheory.ae_restrict_mem hmeas] with u hu
    apply ENNReal.ofReal_le_ofReal
    exact (inverseTangentSliceMetricJacobian_bounds_of_window
      data hclean x u delta (hwindow u hu)).2.le

end

end VPSP.P2NSRSFixedLevelHausdorffBounds

#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.euclideanHausdorffMeasure_inverseTangentSlice_image_le_of_lipschitz
#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.hausdorffMeasure_domain_le_image_of_lower_secant
#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.exists_compact_borel_inverseTangentSlice_twoSidedRawHausdorff_cell
#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.euclideanHausdorffMeasure_domain_le_image_of_lower_secant
#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.euclideanHausdorffMeasure_inverseTangentSlice_domain_le_image_of_lower_secant
#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.exists_compact_borel_inverseTangentSlice_twoSidedEuclideanHausdorff_cell
#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.exists_compact_borel_inverseTangentSlice_areaSqueeze_cell
#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.aemeasurable_inverseTangentSliceMetricJacobian_of_continuousOn
#print axioms VPSP.P2NSRSFixedLevelHausdorffBounds.setLIntegral_inverseTangentSliceMetricJacobian_squeeze_of_window
