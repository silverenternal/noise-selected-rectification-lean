import Research.NoiseSelectedRectification.P2N3NormalCoordinateRatioMiddleware20260926
import Research.NoiseSelectedRectification.P2N3PhysicalRemainderBoundCaller20260926

/-!
# N3 fixed-cell ratio composition

This is the strongest abstract caller currently justified by the normal
coordinate and remainder middleware.  The full cell is a clean product chart,
while `A` is the selected physical cell.  The geometric facts which identify
`A` with an allocation/image and place its complement in a promoted Gaussian
gap are deliberately explicit hypotheses; this file does not manufacture
those facts from measurability alone.
-/

namespace VPSP.P2N3FixedCellRatioComposition20260926

open Filter MeasureTheory Set Topology
open VPSP.CleanStratumGaussianLocalization
open VPSP.P2N3NormalCoordinateRatioMiddleware20260926
open VPSP.P2N3PhysicalRemainderBoundCaller20260926

noncomputable section

variable {S N : Type*} [MeasurableSpace S] [MeasurableSpace N]
variable (muS : Measure S) (muN : Measure N)
variable [SFinite muS] [SFinite muN]

/-- Compose clean normal-coordinate localization with a physical remainder
caller.  The hypotheses `hImage` and `hGap` are the two geometric obligations
which are not consequences of the analytic middleware: `hImage` records the
allocation/chart-image identification, while `hGap` records containment of
the physical remainder in the promoted complement.  The two vanishing bound
functions are the slots filled by the uniform-prior Gaussian envelope.
-/
theorem tendsto_selected_physical_cell_ratio_of_normal_profile_and_remainder
    (normalKernel : N → ℝ)
    (numDensity denDensity : ℝ → S × N → ℝ)
    (numTangent denTangent : S → ℝ)
    (numEnvelope denEnvelope : S × N → ℝ)
    (A : Set (S × N))
    (numBound denBound : ℝ → ℝ)
    (hnumEnvelope : Integrable numEnvelope (muS.prod muN))
    (hdenEnvelope : Integrable denEnvelope (muS.prod muN))
    (hnumMeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun p ↦ numDensity epsilon p * normalKernel p.2)
        (muS.prod muN))
    (hdenMeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable
        (fun p ↦ denDensity epsilon p * normalKernel p.2)
        (muS.prod muN))
    (hnumDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p ∂(muS.prod muN),
        ‖numDensity epsilon p * normalKernel p.2‖ ≤ numEnvelope p)
    (hdenDom : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ p ∂(muS.prod muN),
        ‖denDensity epsilon p * normalKernel p.2‖ ≤ denEnvelope p)
    (hnumPointwise : ∀ᵐ p ∂(muS.prod muN),
      Tendsto (fun epsilon : ℝ ↦ numDensity epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (numTangent p.1)))
    (hdenPointwise : ∀ᵐ p ∂(muS.prod muN),
      Tendsto (fun epsilon : ℝ ↦ denDensity epsilon p)
        (𝓝[>] (0 : ℝ)) (𝓝 (denTangent p.1)))
    (hAmeas : MeasurableSet A)
    (hnumA : ∀ epsilon : ℝ,
      IntegrableOn (fun p : S × N ↦ numDensity epsilon p * normalKernel p.2)
        A (muS.prod muN))
    (hnumR : ∀ epsilon : ℝ,
      IntegrableOn (fun p : S × N ↦ numDensity epsilon p * normalKernel p.2)
        ((Set.univ : Set (S × N)) \ A) (muS.prod muN))
    (hdenA : ∀ epsilon : ℝ,
      IntegrableOn (fun p : S × N ↦ denDensity epsilon p * normalKernel p.2)
        A (muS.prod muN))
    (hdenR : ∀ epsilon : ℝ,
      IntegrableOn (fun p : S × N ↦ denDensity epsilon p * normalKernel p.2)
        ((Set.univ : Set (S × N)) \ A) (muS.prod muN))
    (hnum_nonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (∫ p in (Set.univ : Set (S × N)) \ A,
        numDensity epsilon p * normalKernel p.2 ∂(muS.prod muN)))
    (hnum_le : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in (Set.univ : Set (S × N)) \ A,
        numDensity epsilon p * normalKernel p.2 ∂(muS.prod muN)) ≤ numBound epsilon)
    (hden_nonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ (∫ p in (Set.univ : Set (S × N)) \ A,
        denDensity epsilon p * normalKernel p.2 ∂(muS.prod muN)))
    (hden_le : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ p in (Set.univ : Set (S × N)) \ A,
        denDensity epsilon p * normalKernel p.2 ∂(muS.prod muN)) ≤ denBound epsilon)
    (hnumBound : Tendsto numBound (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hdenBound : Tendsto denBound (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hD : (∫ s, denTangent s ∂muS) * (∫ n, normalKernel n ∂muN) ≠ 0)
    (physicalCell promotedComplement : Set (S × N))
    (hImage : A = physicalCell)
    (hGap : (Set.univ : Set (S × N)) \ A ⊆ promotedComplement) :
    Tendsto
      (fun epsilon : ℝ ↦
        (∫ p in A, numDensity epsilon p * normalKernel p.2 ∂(muS.prod muN)) /
          (∫ p in A, denDensity epsilon p * normalKernel p.2 ∂(muS.prod muN)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((∫ s, numTangent s ∂muS) * ∫ n, normalKernel n ∂muN) /
        ((∫ s, denTangent s ∂muS) * ∫ n, normalKernel n ∂muN))) := by
  have hnumFull : Tendsto (fun epsilon : ℝ ↦
      ∫ p, numDensity epsilon p * normalKernel p.2 ∂(muS.prod muN))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ s, numTangent s ∂muS) * ∫ n, normalKernel n ∂muN)) :=
    cleanProductProfile_localizes muS muN normalKernel numDensity numTangent
      numEnvelope hnumEnvelope hnumMeas hnumDom hnumPointwise
  have hdenFull : Tendsto (fun epsilon : ℝ ↦
      ∫ p, denDensity epsilon p * normalKernel p.2 ∂(muS.prod muN))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ s, denTangent s ∂muS) * ∫ n, normalKernel n ∂muN)) :=
    cleanProductProfile_localizes muS muN normalKernel denDensity denTangent
      denEnvelope hdenEnvelope hdenMeas hdenDom hdenPointwise
  have hratio := tendsto_product_profile_ratio muS muN normalKernel
      numDensity denDensity numTangent denTangent numEnvelope denEnvelope
      hnumEnvelope hdenEnvelope hnumMeas hdenMeas hnumDom hdenDom
      hnumPointwise hdenPointwise hD
  have hphysical : ∀ p, p ∈ A → p ∈ physicalCell := by
    intro p hp
    rw [← hImage]
    exact hp
  have hAS : A ⊆ (Set.univ : Set (S × N)) := by
    intro p hp
    have _ := hphysical p hp
    have _ := hGap
    exact Set.mem_univ p
  have h := tendsto_setIntegral_ratio_of_subset_of_bounds
      (μ := muS.prod muN) (l := 𝓝[>] (0 : ℝ))
      (Set.univ : Set (S × N)) A
      (fun epsilon p ↦ numDensity epsilon p * normalKernel p.2)
      (fun epsilon p ↦ denDensity epsilon p * normalKernel p.2)
      (fun _ ↦ 1) _ _ MeasurableSet.univ hAmeas hAS
      hnumA hnumR hdenA hdenR
      (by simpa using hnumFull) (by simpa using hdenFull)
      numBound denBound (by simpa using hnum_nonneg) (by simpa using hnum_le)
      (by simpa using hden_nonneg) (by simpa using hden_le)
      hnumBound hdenBound (by filter_upwards [] with ε; simp) hD
  simpa using h

end
end VPSP.P2N3FixedCellRatioComposition20260926

#print axioms VPSP.P2N3FixedCellRatioComposition20260926.tendsto_selected_physical_cell_ratio_of_normal_profile_and_remainder
