import Research.NoiseSelectedRectification.P1GeneralFiniteNormalTube

/-!
# Countable arbitrary tangent-by-normal atlas mass bridge

This is the arbitrary-finite-dimensional counterpart of the fixed
one-tangent-coordinate countable tube bridge.  It retains one common ambient
likelihood, literal COV data, true nonlinear residual energy, and a
least-index allocation of an overlapping atlas.  Thus its global integral is
about one density, not a sum of chart-specific surrogates.
-/

namespace VPSP.P1CountableGeneralFiniteNormalTubeMass

open MeasureTheory Set
open scoped BigOperators
open VPSP.P1GeneralFiniteNormalTube
open VPSP.P1FiniteNormalGaussianMass
open VPSP.P1FiniteNormalAnisotropicQuadraticEnvelope
open VPSP.P1FiniteDimensionalTubeJacobian

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

local instance finiteTangentVolume (p : ℕ) :
    Measure.IsAddHaarMeasure volume (G := FiniteTangentCoordinate p) :=
  isAddHaarMeasure_volume_pi (Fin p)

local instance finiteNormalVolume (q : ℕ) :
    Measure.IsAddHaarMeasure volume (G := FiniteNormalCoordinate q) :=
  isAddHaarMeasure_volume_pi (Fin q)

local instance generalFiniteNormalVolume (p q : ℕ) :
    Measure.IsAddHaarMeasure volume (G := GeneralFiniteNormalCoordinate p q) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Actual common-density chart data before the nonlinear residual certificate
has been added. -/
structure CountableGeneralFiniteNormalTubeCoreData (p q : ℕ) where
  chart : ℕ → GeneralFiniteNormalCoordinate p q → GeneralFiniteNormalCoordinate p q
  derivative : ℕ → GeneralFiniteNormalCoordinate p q →
    GeneralFiniteNormalCoordinate p q →L[ℝ] GeneralFiniteNormalCoordinate p q
  ambient : ℝ → GeneralFiniteNormalCoordinate p q → ℝ
  tangential : ℕ → FiniteTangentCoordinate p → ℝ
  residual : ℕ → FiniteTangentCoordinate p → FiniteNormalCoordinate q → G
  tangentSet : ℕ → Set (FiniteTangentCoordinate p)
  normalSet : ℕ → Set (FiniteNormalCoordinate q)
  normalScale : ℕ → Fin q → ℝ
  tangentSet_measurable : ∀ i, MeasurableSet (tangentSet i)
  normalSet_measurable : ∀ i, MeasurableSet (normalSet i)
  ambient_nonneg : ∀ epsilon x, 0 ≤ ambient epsilon x
  derivative_ok : ∀ i z,
    z ∈ generalFiniteNormalDomain (tangentSet i) (normalSet i) →
      HasFDerivWithinAt (chart i) (derivative i z)
        (generalFiniteNormalDomain (tangentSet i) (normalSet i)) z
  injective : ∀ i, Set.InjOn (chart i)
    (generalFiniteNormalDomain (tangentSet i) (normalSet i))
  tangential_integrable : ∀ i, Integrable (tangential i) volume
  tangential_nonneg : ∀ i s, 0 ≤ tangential i s
  normalScale_pos : ∀ i k, 0 < normalScale i k
  coordinate_integrable : ∀ epsilon i, IntegrableOn
    (fun z : GeneralFiniteNormalCoordinate p q =>
      |(derivative i z).det| * ambient epsilon (chart i z))
    (generalFiniteNormalDomain (tangentSet i) (normalSet i)) volume
  coordinate_bound : ∀ epsilon i s, s ∈ tangentSet i → ∀ n, n ∈ normalSet i →
    |(derivative i (s, n)).det| * ambient epsilon (chart i (s, n)) ≤
      tangential i s * Real.exp (-(‖residual i s n‖ ^ 2) / (2 * epsilon ^ 2))

structure CountableGeneralFiniteNormalTubeData (p q : ℕ)
    extends CountableGeneralFiniteNormalTubeCoreData (G := G) p q where
  normal_energy : ∀ i s, s ∈ tangentSet i → ∀ n, n ∈ normalSet i →
    ∑ k, (normalScale i k / 2) ^ 2 * n k ^ 2 ≤ ‖residual i s n‖ ^ 2

/-- A nonlinear normal-form refinement which derives `normal_energy` for an
arbitrary finite tangential chart instead of accepting it as a proxy. -/
structure QuadraticCountableGeneralFiniteNormalTubeRefinement (p q : ℕ) where
  base : CountableGeneralFiniteNormalTubeCoreData (G := G) p q
  linearPart : ℕ → FiniteTangentCoordinate p → FiniteNormalCoordinate q → G
  normalFloor : ℕ → ℝ
  remainderScale : ℕ → ℝ
  normalFloor_pos : ∀ i, 0 < normalFloor i
  normalFloor_le_scale : ∀ i k, normalFloor i ≤ base.normalScale i k
  remainderScale_nonneg : ∀ i, 0 ≤ remainderScale i
  normal_linear_lower : ∀ i s, s ∈ base.tangentSet i → ∀ n, n ∈ base.normalSet i →
    Real.sqrt (finiteWeightedNormalEnergy (base.normalScale i) n) ≤ ‖linearPart i s n‖
  quadratic_remainder : ∀ i s, s ∈ base.tangentSet i → ∀ n, n ∈ base.normalSet i →
    ‖base.residual i s n - linearPart i s n‖ ≤ remainderScale i * (∑ k, n k ^ 2)
  normal_window : ∀ i n, n ∈ base.normalSet i →
    Real.sqrt (∑ k, n k ^ 2) ≤ normalFloor i / (2 * (remainderScale i + 1))

def QuadraticCountableGeneralFiniteNormalTubeRefinement.toGeneralFiniteNormalTubeData
    {p q : ℕ} (data : QuadraticCountableGeneralFiniteNormalTubeRefinement (G := G) p q) :
    CountableGeneralFiniteNormalTubeData (G := G) p q where
  toCountableGeneralFiniteNormalTubeCoreData := data.base
  normal_energy := by
    intro i s hs n hn
    exact anisotropic_energy_lower_of_linear_scale_and_quadratic_remainder
      (data.base.residual i s) (data.linearPart i s) (data.base.normalScale i)
      (data.normalFloor i) (data.remainderScale i) n
      (data.normalFloor_pos i) (data.normalFloor_le_scale i)
      (data.remainderScale_nonneg i) (data.normal_linear_lower i s hs n hn)
      (data.quadratic_remainder i s hs n hn) (data.normal_window i n hn)

def normalNoiseScale (q : ℕ) (epsilon : ℝ) : ℝ := ∏ _ : Fin q, epsilon

def scaleFreeChartBudget {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) (i : ℕ) : ℝ :=
  (∫ s : FiniteTangentCoordinate p, data.tangential i s ∂volume) *
    ∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k

def chartImage {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (i : ℕ) : Set (GeneralFiniteNormalCoordinate p q) :=
  data.chart i '' generalFiniteNormalDomain (data.tangentSet i) (data.normalSet i)

def chartMass {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in chartImage data i, data.ambient epsilon x ∂volume

def rescaledChartMass {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) : ℝ := chartMass data epsilon i / normalNoiseScale q epsilon

def allocatedChartImage {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (i : ℕ) : Set (GeneralFiniteNormalCoordinate p q) :=
  chartImage data i \ ⋃ j ∈ Finset.range i, chartImage data j

def allocatedChartMass {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in allocatedChartImage data i, data.ambient epsilon x ∂volume

def rescaledAllocatedChartMass {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  allocatedChartMass data epsilon i / normalNoiseScale q epsilon

theorem normalNoiseScale_pos (q : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < normalNoiseScale q epsilon := by
  unfold normalNoiseScale
  exact Finset.prod_pos fun _ _ => hepsilon

private theorem normal_factor_eq_noiseScale_mul_scaleFree
    {q : ℕ} (a : Fin q → ℝ) (epsilon : ℝ) :
    (∏ k, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a k) =
      normalNoiseScale q epsilon * ∏ k, (2 * Real.sqrt (2 * Real.pi)) / a k := by
  unfold normalNoiseScale
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  ring

theorem chartMass_le_normalNoiseScale_mul_scaleFreeChartBudget
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) (hepsilon : 0 < epsilon) :
    chartMass data epsilon i ≤ normalNoiseScale q epsilon * scaleFreeChartBudget data i := by
  unfold chartMass chartImage scaleFreeChartBudget
  have hlocal := integralOn_generalFiniteNormalChartImage_le
    (data.chart i) (data.derivative i) (data.ambient epsilon) (data.tangential i)
    (data.residual i) (data.tangentSet i) (data.normalSet i) (data.normalScale i) epsilon
    (data.tangentSet_measurable i) (data.normalSet_measurable i)
    (by intro z hz; exact data.derivative_ok i z hz)
    (data.injective i) (data.tangential_integrable i) (data.tangential_nonneg i)
    (data.normalScale_pos i) hepsilon (data.coordinate_integrable epsilon i)
    (by intro s hs n hn; exact data.coordinate_bound epsilon i s hs n hn)
    (by intro s hs n hn; exact data.normal_energy i s hs n hn)
  rw [normal_factor_eq_noiseScale_mul_scaleFree (data.normalScale i) epsilon] at hlocal
  simpa [mul_comm, mul_left_comm, mul_assoc] using hlocal

theorem chartMass_nonneg {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) : 0 ≤ chartMass data epsilon i := by
  unfold chartMass
  exact integral_nonneg_of_ae <|
    ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon x)

theorem rescaledChartMass_nonneg {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) : 0 ≤ rescaledChartMass data epsilon i := by
  unfold rescaledChartMass
  exact div_nonneg (chartMass_nonneg data epsilon i) (normalNoiseScale_pos q hepsilon).le

theorem rescaledChartMass_le_scaleFreeChartBudget
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) (hepsilon : 0 < epsilon) :
    rescaledChartMass data epsilon i ≤ scaleFreeChartBudget data i := by
  unfold rescaledChartMass
  apply (div_le_iff₀ (normalNoiseScale_pos q hepsilon)).2
  calc
    chartMass data epsilon i ≤ normalNoiseScale q epsilon * scaleFreeChartBudget data i :=
      chartMass_le_normalNoiseScale_mul_scaleFreeChartBudget data epsilon i hepsilon
    _ = scaleFreeChartBudget data i * normalNoiseScale q epsilon := by ring

theorem scaleFreeChartBudget_nonneg {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) (i : ℕ) :
    0 ≤ scaleFreeChartBudget data i := by
  unfold scaleFreeChartBudget
  apply mul_nonneg
  · exact integral_nonneg_of_ae <| ae_of_all volume (data.tangential_nonneg i)
  · exact Finset.prod_nonneg fun k _ =>
      div_nonneg (by positivity) (data.normalScale_pos i k).le

theorem summable_rescaledChartMass_of_summable_scaleFreeChartBudget
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (hbudget : Summable (scaleFreeChartBudget data))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    Summable (rescaledChartMass data epsilon) := by
  apply hbudget.of_nonneg_of_le
  · intro i
    exact rescaledChartMass_nonneg data hepsilon i
  · intro i
    exact rescaledChartMass_le_scaleFreeChartBudget data epsilon i hepsilon

theorem allocatedChartImage_subset {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) (i : ℕ) :
    allocatedChartImage data i ⊆ chartImage data i := by
  intro x hx
  exact hx.1

theorem allocatedChartImage_pairwise_disjoint {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) :
    Pairwise (Function.onFun Disjoint (allocatedChartImage data)) := by
  classical
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  change x ∈ chartImage data i ∧ x ∉ ⋃ k ∈ Finset.range i, chartImage data k at hxi
  change x ∈ chartImage data j ∧ x ∉ ⋃ k ∈ Finset.range j, chartImage data k at hxj
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · apply hxj.2
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hij_lt, hxi.1⟩⟩
  · apply hxi.2
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hji_lt, hxj.1⟩⟩

theorem iUnion_allocatedChartImage_eq_iUnion_chartImage {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) :
    (⋃ i, allocatedChartImage data i) = ⋃ i, chartImage data i := by
  classical
  apply Set.Subset.antisymm
  · exact Set.iUnion_mono fun i => allocatedChartImage_subset data i
  · intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨i, hxi⟩
    let exists_index : ∃ k : ℕ, x ∈ chartImage data k := ⟨i, hxi⟩
    let m : ℕ := Nat.find exists_index
    refine Set.mem_iUnion.2 ⟨m, ?_⟩
    constructor
    · exact Nat.find_spec exists_index
    · intro hprevious
      rcases Set.mem_iUnion.1 hprevious with ⟨k, hprevious⟩
      rcases Set.mem_iUnion.1 hprevious with ⟨hk, hxk⟩
      exact (not_le_of_gt (Finset.mem_range.1 hk))
        (Nat.find_min' exists_index hxk)

theorem allocatedChartImage_measurable {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (image_measurable : ∀ i, MeasurableSet (chartImage data i)) (i : ℕ) :
    MeasurableSet (allocatedChartImage data i) := by
  unfold allocatedChartImage
  exact (image_measurable i).diff <|
    Finset.measurableSet_biUnion (Finset.range i) (fun j _ => image_measurable j)

theorem chartImage_integrableOn {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) : IntegrableOn (data.ambient epsilon) (chartImage data i) volume := by
  unfold chartImage
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
    (data.chart i) (data.derivative i)
    (generalFiniteNormalDomain (data.tangentSet i) (data.normalSet i))
    ((data.tangentSet_measurable i).prod (data.normalSet_measurable i))
    (fun z hz => data.derivative_ok i z hz) (data.injective i) (data.ambient epsilon)).mpr
  exact data.coordinate_integrable epsilon i

theorem allocatedChartMass_nonneg {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) : 0 ≤ allocatedChartMass data epsilon i := by
  unfold allocatedChartMass
  exact integral_nonneg_of_ae <|
    ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon x)

theorem allocatedChartMass_le_chartMass {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (i : ℕ) : allocatedChartMass data epsilon i ≤ chartMass data epsilon i := by
  unfold allocatedChartMass chartMass
  apply integral_mono_measure
  · exact Measure.restrict_mono (allocatedChartImage_subset data i) le_rfl
  · exact ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon x)
  · exact chartImage_integrableOn data epsilon i

theorem rescaledAllocatedChartMass_nonneg {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    0 ≤ rescaledAllocatedChartMass data epsilon i := by
  unfold rescaledAllocatedChartMass
  exact div_nonneg (allocatedChartMass_nonneg data epsilon i)
    (normalNoiseScale_pos q hepsilon).le

theorem rescaledAllocatedChartMass_le_rescaledChartMass {p q : ℕ}
    (data : CountableGeneralFiniteNormalTubeData (G := G) p q) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    rescaledAllocatedChartMass data epsilon i ≤ rescaledChartMass data epsilon i := by
  unfold rescaledAllocatedChartMass rescaledChartMass
  exact div_le_div_of_nonneg_right (allocatedChartMass_le_chartMass data epsilon i)
    (normalNoiseScale_pos q hepsilon).le

theorem summable_rescaledAllocatedChartMass_of_summable_scaleFreeChartBudget
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (hbudget : Summable (scaleFreeChartBudget data))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    Summable (rescaledAllocatedChartMass data epsilon) := by
  have hraw := summable_rescaledChartMass_of_summable_scaleFreeChartBudget
    data hbudget epsilon hepsilon
  apply hraw.of_nonneg_of_le
  · intro i
    exact rescaledAllocatedChartMass_nonneg data hepsilon i
  · intro i
    exact rescaledAllocatedChartMass_le_rescaledChartMass data hepsilon i

theorem integralOn_iUnion_chartImage_eq_tsum_allocatedChartMass
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (epsilon : ℝ) (image_measurable : ∀ i, MeasurableSet (chartImage data i))
    (global_integrable : IntegrableOn (data.ambient epsilon) (⋃ i, chartImage data i) volume) :
    ∫ x in (⋃ i, chartImage data i), data.ambient epsilon x ∂volume =
      ∑' i, allocatedChartMass data epsilon i := by
  have hglobal_allocated : IntegrableOn (data.ambient epsilon)
      (⋃ i, allocatedChartImage data i) volume := by
    rw [iUnion_allocatedChartImage_eq_iUnion_chartImage data]
    exact global_integrable
  rw [← iUnion_allocatedChartImage_eq_iUnion_chartImage data]
  rw [integral_iUnion
    (fun i => allocatedChartImage_measurable data image_measurable i)
    (allocatedChartImage_pairwise_disjoint data) hglobal_allocated]
  apply tsum_congr
  intro i
  unfold allocatedChartMass
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem
    (allocatedChartImage_measurable data image_measurable i)] with x _
  rfl

theorem rescaled_integralOn_iUnion_chartImage_le_tsum_scaleFreeChartBudget
    {p q : ℕ} (data : CountableGeneralFiniteNormalTubeData (G := G) p q)
    (hbudget : Summable (scaleFreeChartBudget data))
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (image_measurable : ∀ i, MeasurableSet (chartImage data i))
    (global_integrable : IntegrableOn (data.ambient epsilon) (⋃ i, chartImage data i) volume) :
    (∫ x in (⋃ i, chartImage data i), data.ambient epsilon x ∂volume) /
      normalNoiseScale q epsilon ≤ ∑' i, scaleFreeChartBudget data i := by
  have hallocated := summable_rescaledAllocatedChartMass_of_summable_scaleFreeChartBudget
    data hbudget epsilon hepsilon
  rw [integralOn_iUnion_chartImage_eq_tsum_allocatedChartMass
    data epsilon image_measurable global_integrable]
  rw [← tsum_div_const]
  exact hallocated.tsum_le_tsum
    (fun i =>
      (rescaledAllocatedChartMass_le_rescaledChartMass data hepsilon i).trans
        (rescaledChartMass_le_scaleFreeChartBudget data epsilon i hepsilon)) hbudget

end

end VPSP.P1CountableGeneralFiniteNormalTubeMass

#print axioms VPSP.P1CountableGeneralFiniteNormalTubeMass.QuadraticCountableGeneralFiniteNormalTubeRefinement.toGeneralFiniteNormalTubeData
#print axioms VPSP.P1CountableGeneralFiniteNormalTubeMass.chartMass_le_normalNoiseScale_mul_scaleFreeChartBudget
#print axioms VPSP.P1CountableGeneralFiniteNormalTubeMass.integralOn_iUnion_chartImage_eq_tsum_allocatedChartMass
#print axioms VPSP.P1CountableGeneralFiniteNormalTubeMass.rescaled_integralOn_iUnion_chartImage_le_tsum_scaleFreeChartBudget
