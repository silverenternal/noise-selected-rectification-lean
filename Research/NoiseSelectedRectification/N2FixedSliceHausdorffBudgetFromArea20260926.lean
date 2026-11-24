import Research.NoiseSelectedRectification.N2DisjointificationImageCharacterization20260926
import Research.NoiseSelectedRectification.P2N1ExternalInjectiveAreaInterface20260926

/-!
# Fixed-slice Hausdorff budget from an injective area certificate

Each physical slice supplies an explicit injective area certificate. Pairwise
disjointness and owner containment then give a fibrewise Hausdorff budget;
source-to-image injectivity and density comparison are never inferred.
-/
namespace VPSP.N2FixedSliceHausdorffBudgetFromArea20260926

open Set MeasureTheory
open scoped BigOperators ENNReal
open VPSP.P2N1ExternalInjectiveAreaInterface20260926

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

/-- A family of certified fixed-dimensional slices has a Hausdorff measure
budget on every repeated owner fibre. -/
theorem tsum_areaIntegral_fiber_le_owner_region
    {ι : Type*} (f : ℕ → E → F) (S : ℕ → Set E) (c : ℕ → E → ℝ)
    (label : ℕ → ι) (ownerRegion : ι → Set F)
    [Countable ι]
    (hcert : ∀ n, ExternalInjectiveAreaCertificate (f n) (S n) (c n))
    (hdisj : Pairwise (Function.onFun Disjoint (fun n => f n '' S n)))
    (hsub : ∀ n, f n '' S n ⊆ ownerRegion (label n)) :
    ∀ a, (∑' b : (label ⁻¹' ({a} : Set ι)),
      ∫⁻ x in S (b : ℕ), ENNReal.ofReal (c (b : ℕ) x)
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E))) ≤
      Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) (ownerRegion a) := by
  intro a
  have hmeas : ∀ n, MeasurableSet (f n '' S n) :=
    fun n => (hcert n).measurable_image
  have hbudget :=
    N2DisjointOwnerFiberMeasureBudget20260926.tsum_measure_fiber_le_owner_region
      (Measure.euclideanHausdorffMeasure (Module.finrank ℝ E))
      (fun n => f n '' S n) label ownerRegion hmeas hdisj hsub a
  calc
    (∑' b : (label ⁻¹' ({a} : Set ι)),
        ∫⁻ x in S (b : ℕ), ENNReal.ofReal (c (b : ℕ) x)
          ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E))) =
      ∑' b : (label ⁻¹' ({a} : Set ι)),
        Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)
          (f (b : ℕ) '' S (b : ℕ)) := by
      apply tsum_congr
      intro b
      exact ((weighted_image_eq_integral_of_certificate (hcert (b : ℕ))).symm)
    _ ≤ Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) (ownerRegion a) := hbudget

/-- A finite collection of certified image slices consumes at most the total
owner-region Hausdorff budget; repeated owner labels are allowed. -/
theorem finset_sum_areaIntegral_le_owner_tsum
    {ι : Type*} [Countable ι]
    (f : ℕ → E → F) (S : ℕ → Set E) (c : ℕ → E → ℝ)
    (label : ℕ → ι) (ownerRegion : ι → Set F)
    [DecidableEq ι] (head : Finset ℕ)
    (hcert : ∀ n, ExternalInjectiveAreaCertificate (f n) (S n) (c n))
    (hdisj : Pairwise (Function.onFun Disjoint (fun n => f n '' S n)))
    (hsub : ∀ n, f n '' S n ⊆ ownerRegion (label n)) :
    (∑ n ∈ head, ∫⁻ x in S n, ENNReal.ofReal (c n x)
      ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E))) ≤
      ∑' a : ι, Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)
        (ownerRegion a) := by
  have hbudget := tsum_areaIntegral_fiber_le_owner_region
    f S c label ownerRegion hcert hdisj hsub
  calc
    (∑ n ∈ head, ∫⁻ x in S n, ENNReal.ofReal (c n x)
        ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E))) ≤
        ∑' n : ℕ, ∫⁻ x in S n, ENNReal.ofReal (c n x)
          ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)) :=
      ENNReal.sum_le_tsum head
    _ = ∑' a : ι, ∑' b : (label ⁻¹' ({a} : Set ι)),
        ∫⁻ x in S (b : ℕ), ENNReal.ofReal (c (b : ℕ) x)
          ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)) := by
      exact (ENNReal.tsum_fiberwise
        (fun n : ℕ => ∫⁻ x in S n, ENNReal.ofReal (c n x)
          ∂(Measure.euclideanHausdorffMeasure (Module.finrank ℝ E))) label).symm
    _ ≤ ∑' a : ι, Measure.euclideanHausdorffMeasure (Module.finrank ℝ E)
        (ownerRegion a) := ENNReal.tsum_le_tsum hbudget

end
end VPSP.N2FixedSliceHausdorffBudgetFromArea20260926

#print axioms VPSP.N2FixedSliceHausdorffBudgetFromArea20260926.tsum_areaIntegral_fiber_le_owner_region
#print axioms VPSP.N2FixedSliceHausdorffBudgetFromArea20260926.finset_sum_areaIntegral_le_owner_tsum
