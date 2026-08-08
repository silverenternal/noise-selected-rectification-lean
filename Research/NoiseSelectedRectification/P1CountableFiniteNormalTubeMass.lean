import Research.NoiseSelectedRectification.P1FiniteNormalTube

/-!
# Countable arbitrary-finite-rank tube-mass bridge

This module lifts the *actual* finite-rank chart estimate to a countable
family with one fixed finite normal rank.  Its tightness budget is calculated
from the tangential integral and every normal scale; it is not a supplied
sequence of ambient likelihood envelopes.  The result remains deliberately
conditional on a measurable/injective chart family and a summability fact for
that displayed geometric budget.  Constructing those objects from a general
nonproper clean fibre is the separate nonlinear coarea task of P1.
-/

namespace VPSP.P1CountableFiniteNormalTubeMass

open MeasureTheory Set
open scoped BigOperators
open VPSP.P1FiniteNormalGaussianMass
open VPSP.P1FiniteNormalTube
open VPSP.P1FiniteNormalAnisotropicQuadraticEnvelope
open VPSP.P1FiniteDimensionalTubeJacobian

noncomputable section

variable {G : Type*} [NormedAddCommGroup G]

local instance finiteNormalVolume (q : ℕ) :
    Measure.IsAddHaarMeasure volume (G := FiniteNormalCoordinate q) :=
  isAddHaarMeasure_volume_pi (Fin q)

local instance finiteNormalTubeVolume (q : ℕ) :
    Measure.IsAddHaarMeasure volume (G := FiniteNormalTubeCoordinate q) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- A literal countable family of one-tangent, fixed-finite-normal charts.
Every field is about the actual positive-noise likelihood, derivative, and
residual.  In particular, `normal_energy` is not a posterior proxy. -/
structure CountableFiniteNormalTubeCoreData (q : ℕ) where
  chart : ℕ → FiniteNormalTubeCoordinate q → FiniteNormalTubeCoordinate q
  derivative : ℕ → FiniteNormalTubeCoordinate q →
    FiniteNormalTubeCoordinate q →L[ℝ] FiniteNormalTubeCoordinate q
  /-- One global positive-noise likelihood.  It is deliberately not chart
  indexed: after overlap allocation, every chart must integrate the same
  posterior density rather than a chart-dependent surrogate. -/
  ambient : ℝ → FiniteNormalTubeCoordinate q → ℝ
  tangential : ℕ → ℝ → ℝ
  residual : ℕ → ℝ → FiniteNormalCoordinate q → G
  tangentSet : ℕ → Set ℝ
  normalSet : ℕ → Set (FiniteNormalCoordinate q)
  normalScale : ℕ → Fin q → ℝ
  tangentSet_measurable : ∀ i, MeasurableSet (tangentSet i)
  normalSet_measurable : ∀ i, MeasurableSet (normalSet i)
  ambient_nonneg : ∀ epsilon x, 0 ≤ ambient epsilon x
  derivative_ok : ∀ i z,
    z ∈ finiteNormalTubeDomain (tangentSet i) (normalSet i) →
      HasFDerivWithinAt (chart i) (derivative i z)
        (finiteNormalTubeDomain (tangentSet i) (normalSet i)) z
  injective : ∀ i, Set.InjOn (chart i)
    (finiteNormalTubeDomain (tangentSet i) (normalSet i))
  tangential_integrable : ∀ i, Integrable (tangential i) volume
  tangential_nonneg : ∀ i s, 0 ≤ tangential i s
  normalScale_pos : ∀ i k, 0 < normalScale i k
  coordinate_integrable : ∀ epsilon i, IntegrableOn
    (fun z : FiniteNormalTubeCoordinate q =>
      |(derivative i z).det| * ambient epsilon (chart i z))
    (finiteNormalTubeDomain (tangentSet i) (normalSet i)) volume
  coordinate_bound : ∀ epsilon i s, s ∈ tangentSet i → ∀ n, n ∈ normalSet i →
    |(derivative i (s, n)).det| * ambient epsilon (chart i (s, n)) ≤
      tangential i s * Real.exp (-(‖residual i s n‖ ^ 2) / (2 * epsilon ^ 2))

/-- The core data together with a verified lower bound for the **actual**
nonlinear residual.  The quadratic refinement below constructs this field;
it is not an ambient-likelihood proxy. -/
structure CountableFiniteNormalTubeData (q : ℕ)
    extends CountableFiniteNormalTubeCoreData (G := G) q where
  normal_energy : ∀ i s, s ∈ tangentSet i → ∀ n, n ∈ normalSet i →
    ∑ k, (normalScale i k / 2) ^ 2 * n k ^ 2 ≤ ‖residual i s n‖ ^ 2

/-- A countable finite-rank atlas whose normal-energy field is obtained from
an anisotropic first-order normal form plus a quadratic remainder.  The lower
normal floor only sets the admissible nonlinear window; it is not substituted
for the individual scales in the Gaussian coefficient. -/
structure QuadraticCountableFiniteNormalTubeRefinement (q : ℕ) where
  base : CountableFiniteNormalTubeCoreData (G := G) q
  linearPart : ℕ → ℝ → FiniteNormalCoordinate q → G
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

/-- Materialize the actual-residual energy certificate from the nonlinear
normal form.  Thus later countable mass theorems can consume the same data
interface whether the energy lower bound was direct or derived. -/
def QuadraticCountableFiniteNormalTubeRefinement.toFiniteNormalTubeData
    {q : ℕ} (data : QuadraticCountableFiniteNormalTubeRefinement (G := G) q) :
    CountableFiniteNormalTubeData (G := G) q where
  toCountableFiniteNormalTubeCoreData := data.base
  normal_energy := by
    intro i s hs n hn
    exact anisotropic_energy_lower_of_linear_scale_and_quadratic_remainder
      (data.base.residual i s) (data.linearPart i s) (data.base.normalScale i)
      (data.normalFloor i) (data.remainderScale i) n
      (data.normalFloor_pos i) (data.normalFloor_le_scale i)
      (data.remainderScale_nonneg i) (data.normal_linear_lower i s hs n hn)
      (data.quadratic_remainder i s hs n hn) (data.normal_window i n hn)

/-- The exact image mass of the `i`-th actual chart. -/
def chartMass {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in data.chart i '' finiteNormalTubeDomain (data.tangentSet i) (data.normalSet i),
    data.ambient epsilon x ∂volume

/-- The product of the independent small-noise scales.  It is definitionally
the finite product `epsilon^q`, written as a product so the proof never hides
which normal directions have been integrated. -/
def normalNoiseScale (q : ℕ) (epsilon : ℝ) : ℝ := ∏ _ : Fin q, epsilon

/-- The scale-free geometric chart budget.  It is formed from the actual
tangential integral and the reciprocal of each normal scale. -/
def scaleFreeChartBudget {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (i : ℕ) : ℝ :=
  (∫ s : ℝ, data.tangential i s ∂volume) *
    ∏ k, (2 * Real.sqrt (2 * Real.pi)) / data.normalScale i k

/-- The chart mass after division by the natural `q`-normal noise product. -/
def rescaledChartMass {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  chartMass data epsilon i / normalNoiseScale q epsilon

/-- The literal chart image used by the countable cover. -/
def chartImage {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (i : ℕ) : Set (FiniteNormalTubeCoordinate q) :=
  data.chart i '' finiteNormalTubeDomain (data.tangentSet i) (data.normalSet i)

/-- Least-index allocation of an overlapping countable atlas.  Because the
ambient likelihood is common to all charts, these allocated sets can be used
to reassemble one genuine global posterior mass rather than chart surrogates.
-/
def allocatedChartImage {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (i : ℕ) : Set (FiniteNormalTubeCoordinate q) :=
  chartImage data i \ ⋃ j ∈ Finset.range i, chartImage data j

def allocatedChartMass {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  ∫ x in allocatedChartImage data i, data.ambient epsilon x ∂volume

def rescaledAllocatedChartMass {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (epsilon : ℝ) (i : ℕ) : ℝ :=
  allocatedChartMass data epsilon i / normalNoiseScale q epsilon

theorem allocatedChartImage_subset {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (i : ℕ) :
    allocatedChartImage data i ⊆ chartImage data i := by
  intro x hx
  exact hx.1

theorem allocatedChartImage_pairwise_disjoint {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) :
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

theorem iUnion_allocatedChartImage_eq_iUnion_chartImage {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) :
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

theorem allocatedChartImage_measurable {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q)
    (image_measurable : ∀ i, MeasurableSet (chartImage data i)) (i : ℕ) :
    MeasurableSet (allocatedChartImage data i) := by
  unfold allocatedChartImage
  exact (image_measurable i).diff <|
    Finset.measurableSet_biUnion (Finset.range i) (fun j _ => image_measurable j)

theorem normalNoiseScale_pos (q : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < normalNoiseScale q epsilon := by
  unfold normalNoiseScale
  exact Finset.prod_pos fun _ _ => hepsilon

private theorem normal_factor_eq_noiseScale_mul_scaleFree
    {q : ℕ} (a : Fin q → ℝ) (epsilon : ℝ) :
    (∏ k, (2 * Real.sqrt (2 * Real.pi) * epsilon) / a k) =
      normalNoiseScale q epsilon *
        ∏ k, (2 * Real.sqrt (2 * Real.pi)) / a k := by
  unfold normalNoiseScale
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  ring

/-- One genuine chart mass is bounded by the natural finite-normal noise
scale times its explicit scale-free geometry budget. -/
theorem chartMass_le_normalNoiseScale_mul_scaleFreeChartBudget
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (epsilon : ℝ) (i : ℕ) (hepsilon : 0 < epsilon) :
    chartMass data epsilon i ≤
      normalNoiseScale q epsilon * scaleFreeChartBudget data i := by
  unfold chartMass scaleFreeChartBudget
  have hlocal := integralOn_finiteNormalChartImage_le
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

/-- Dividing by the exact normal noise product leaves one epsilon-independent
geometric chart budget. -/
theorem rescaledChartMass_le_scaleFreeChartBudget
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (epsilon : ℝ) (i : ℕ) (hepsilon : 0 < epsilon) :
    rescaledChartMass data epsilon i ≤ scaleFreeChartBudget data i := by
  unfold rescaledChartMass
  apply (div_le_iff₀ (normalNoiseScale_pos q hepsilon)).2
  calc
    chartMass data epsilon i ≤
        normalNoiseScale q epsilon * scaleFreeChartBudget data i :=
      chartMass_le_normalNoiseScale_mul_scaleFreeChartBudget data epsilon i hepsilon
    _ = scaleFreeChartBudget data i * normalNoiseScale q epsilon := by ring

theorem chartMass_nonneg {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (epsilon : ℝ) (i : ℕ) :
    0 ≤ chartMass data epsilon i := by
  unfold chartMass
  exact integral_nonneg_of_ae <|
    ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon x)

theorem chartImage_integrableOn {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (epsilon : ℝ) (i : ℕ) :
    IntegrableOn (data.ambient epsilon) (chartImage data i) volume := by
  unfold chartImage
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
    (data.chart i) (data.derivative i)
    (finiteNormalTubeDomain (data.tangentSet i) (data.normalSet i))
    ((data.tangentSet_measurable i).prod (data.normalSet_measurable i))
    (fun z hz => data.derivative_ok i z hz) (data.injective i) (data.ambient epsilon)).mpr
  exact data.coordinate_integrable epsilon i

theorem allocatedChartMass_nonneg {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (epsilon : ℝ) (i : ℕ) :
    0 ≤ allocatedChartMass data epsilon i := by
  unfold allocatedChartMass
  exact integral_nonneg_of_ae <|
    ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon x)

theorem allocatedChartMass_le_chartMass {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) (epsilon : ℝ) (i : ℕ) :
    allocatedChartMass data epsilon i ≤ chartMass data epsilon i := by
  unfold allocatedChartMass chartMass
  apply integral_mono_measure
  · exact Measure.restrict_mono (allocatedChartImage_subset data i) le_rfl
  · exact ae_restrict_of_ae (ae_of_all volume fun x => data.ambient_nonneg epsilon x)
  · exact chartImage_integrableOn data epsilon i

theorem rescaledChartMass_nonneg {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (i : ℕ) :
    0 ≤ rescaledChartMass data epsilon i := by
  unfold rescaledChartMass
  exact div_nonneg (chartMass_nonneg data epsilon i) (normalNoiseScale_pos q hepsilon).le

theorem rescaledAllocatedChartMass_nonneg {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    0 ≤ rescaledAllocatedChartMass data epsilon i := by
  unfold rescaledAllocatedChartMass
  exact div_nonneg (allocatedChartMass_nonneg data epsilon i)
    (normalNoiseScale_pos q hepsilon).le

theorem rescaledAllocatedChartMass_le_rescaledChartMass {q : ℕ}
    (data : CountableFiniteNormalTubeData (G := G) q) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (i : ℕ) :
    rescaledAllocatedChartMass data epsilon i ≤ rescaledChartMass data epsilon i := by
  unfold rescaledAllocatedChartMass rescaledChartMass
  exact div_le_div_of_nonneg_right (allocatedChartMass_le_chartMass data epsilon i)
    (normalNoiseScale_pos q hepsilon).le

/-- A summable family of the displayed tangential/normal geometry budgets
controls the whole countable family of *actual* rescaled chart masses at each
positive noise level.  No ambient chart-mass envelope is an input. -/
theorem summable_rescaledChartMass_of_summable_scaleFreeChartBudget
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
    (hbudget : Summable (scaleFreeChartBudget data))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    Summable (rescaledChartMass data epsilon) := by
  apply hbudget.of_nonneg_of_le
  · intro i
    exact rescaledChartMass_nonneg data hepsilon i
  · intro i
    exact rescaledChartMass_le_scaleFreeChartBudget data epsilon i hepsilon

/-- The least-index pieces of the common-density atlas inherit the same
epsilon-uniform summability certificate.  This is the form usable by a later
finite-head/tail posterior reassembly theorem. -/
theorem summable_rescaledAllocatedChartMass_of_summable_scaleFreeChartBudget
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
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

/-- Exact reassembly of a measurable overlapping countable atlas.  The key
point is that `ambient` is common to every chart, so the allocated integrals
really are pieces of one posterior density. -/
theorem integralOn_iUnion_chartImage_eq_tsum_allocatedChartMass
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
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

/-- A common-density countable finite-rank atlas has an epsilon-uniform
global covered-mass bound after division by its literal normal noise product.
The only summability premise is the displayed scale-free geometric budget. -/
theorem rescaled_integralOn_iUnion_chartImage_le_tsum_scaleFreeChartBudget
    {q : ℕ} (data : CountableFiniteNormalTubeData (G := G) q)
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
    (fun i => rescaledAllocatedChartMass_le_rescaledChartMass data hepsilon i |>.trans
      (rescaledChartMass_le_scaleFreeChartBudget data epsilon i hepsilon)) hbudget

end

end VPSP.P1CountableFiniteNormalTubeMass

#print axioms VPSP.P1CountableFiniteNormalTubeMass.chartMass_le_normalNoiseScale_mul_scaleFreeChartBudget
#print axioms VPSP.P1CountableFiniteNormalTubeMass.rescaledChartMass_le_scaleFreeChartBudget
#print axioms VPSP.P1CountableFiniteNormalTubeMass.summable_rescaledChartMass_of_summable_scaleFreeChartBudget
#print axioms VPSP.P1CountableFiniteNormalTubeMass.summable_rescaledAllocatedChartMass_of_summable_scaleFreeChartBudget
#print axioms VPSP.P1CountableFiniteNormalTubeMass.integralOn_iUnion_chartImage_eq_tsum_allocatedChartMass
#print axioms VPSP.P1CountableFiniteNormalTubeMass.rescaled_integralOn_iUnion_chartImage_le_tsum_scaleFreeChartBudget
#print axioms VPSP.P1CountableFiniteNormalTubeMass.QuadraticCountableFiniteNormalTubeRefinement.toFiniteNormalTubeData
