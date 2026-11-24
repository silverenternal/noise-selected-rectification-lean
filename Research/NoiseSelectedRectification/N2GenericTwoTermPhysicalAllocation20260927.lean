import Mathlib

/-! A class-level two-term assembly theorem for a physical mixed-codimension
allocation. The hypotheses expose the analytic chart, countable domination,
and cemetery obligations; no generic forward map is silently certified. -/

namespace VPSP.N2GenericTwoTermPhysicalAllocation20260927

open Filter MeasureTheory Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

/-- First-variation DCT on a fixed normal-coordinate measure space. -/
theorem sheet_firstVariation_integral
    (quotient : ℝ → X → ℝ) (variation majorant : X → ℝ)
    (hmeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (quotient epsilon) mu)
    (hbound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ x ∂mu, ‖quotient epsilon x‖ ≤ majorant x)
    (hint : Integrable majorant mu)
    (hpoint : ∀ᵐ x ∂mu,
      Tendsto (fun epsilon => quotient epsilon x) (𝓝[>] (0 : ℝ))
        (𝓝 (variation x))) :
    Tendsto (fun epsilon : ℝ => ∫ x, quotient epsilon x ∂mu)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, variation x ∂mu)) := by
  exact tendsto_integral_filter_of_dominated_convergence majorant
    hmeas hbound hint hpoint

/-- Tannery's theorem for scaled physical isolated-cell masses. -/
theorem isolated_scaled_tsum
    (scaled : ℝ → ℕ → ℝ) (coefficient majorant : ℕ → ℝ)
    (hsum : Summable majorant)
    (hpoint : ∀ i, Tendsto (fun epsilon => scaled epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (coefficient i)))
    (hbound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i, ‖scaled epsilon i‖ ≤ majorant i) :
    Tendsto (fun epsilon : ℝ => ∑' i, scaled epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i, coefficient i)) := by
  exact tendsto_tsum_of_dominated_convergence hsum hpoint hbound

/-- Algebraic assembly from the physical allocation. The hypotheses are
upstream chart/series/cemetery conclusions, not an assumed full expansion. -/
theorem twoTerm_of_physical_partition
    (q : ℕ) (evidence sheet isolated cemetery : ℝ → ℝ)
    (L B A : ℝ)
    (hpartition : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      evidence epsilon = sheet epsilon + isolated epsilon + cemetery epsilon)
    (hsheet : Tendsto (fun epsilon : ℝ =>
      (sheet epsilon - L * epsilon ^ q) / epsilon ^ (q + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 B))
    (hisolated : Tendsto (fun epsilon : ℝ =>
      isolated epsilon / epsilon ^ (q + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 A))
    (hcemetery : Tendsto (fun epsilon : ℝ =>
      cemetery epsilon / epsilon ^ (q + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ =>
      (evidence epsilon - L * epsilon ^ q -
        (B + A) * epsilon ^ (q + 1)) / epsilon ^ (q + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsum := ((hsheet.add hisolated).add hcemetery).sub_const (B + A)
  have hidentity : (fun epsilon : ℝ =>
      (evidence epsilon - L * epsilon ^ q -
        (B + A) * epsilon ^ (q + 1)) / epsilon ^ (q + 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon =>
        (sheet epsilon - L * epsilon ^ q) / epsilon ^ (q + 1) +
        isolated epsilon / epsilon ^ (q + 1) +
        cemetery epsilon / epsilon ^ (q + 1) - (B + A)) := by
    filter_upwards [hpartition, self_mem_nhdsWithin] with epsilon hp hepsilon
    have hpos : 0 < epsilon := hepsilon
    rw [hp]
    field_simp [ne_of_gt (pow_pos hpos (q + 1))]
    ring
  simpa using hsum.congr' hidentity.symm

/-- The reusable mixed-codimension criterion in analytic chart form. The
fixed-coordinate first variation and uniform series domination are concrete
proof obligations; the physical partition prevents coefficient substitution
between different allocations. -/
theorem twoTerm_of_chartVariation_and_countableDomination
    (q : ℕ) (evidence sheet isolated cemetery : ℝ → ℝ)
    (L : ℝ) (quotient : ℝ → X → ℝ) (variation majorant : X → ℝ)
    (scaled : ℝ → ℕ → ℝ) (coefficient cellMajorant : ℕ → ℝ)
    (hpartition : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      evidence epsilon = sheet epsilon + isolated epsilon + cemetery epsilon)
    (hsheetIdentity : (fun epsilon : ℝ =>
      (sheet epsilon - L * epsilon ^ q) / epsilon ^ (q + 1)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun epsilon => ∫ x, quotient epsilon x ∂mu))
    (hmeas : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (quotient epsilon) mu)
    (hvariationBound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ x ∂mu, ‖quotient epsilon x‖ ≤ majorant x)
    (hmajorantInt : Integrable majorant mu)
    (hvariation : ∀ᵐ x ∂mu,
      Tendsto (fun epsilon => quotient epsilon x) (𝓝[>] (0 : ℝ))
        (𝓝 (variation x)))
    (hisolatedIdentity : (fun epsilon : ℝ =>
      isolated epsilon / epsilon ^ (q + 1)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun epsilon => ∑' i, scaled epsilon i))
    (hcellSum : Summable cellMajorant)
    (hcellPoint : ∀ i, Tendsto (fun epsilon => scaled epsilon i)
      (𝓝[>] (0 : ℝ)) (𝓝 (coefficient i)))
    (hcellBound : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i, ‖scaled epsilon i‖ ≤ cellMajorant i)
    (hcemetery : Tendsto (fun epsilon : ℝ =>
      cemetery epsilon / epsilon ^ (q + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ =>
      (evidence epsilon - L * epsilon ^ q -
        ((∫ x, variation x ∂mu) + ∑' i, coefficient i) *
          epsilon ^ (q + 1)) / epsilon ^ (q + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsheet := sheet_firstVariation_integral mu quotient variation majorant
    hmeas hvariationBound hmajorantInt hvariation
  have hsheet' : Tendsto (fun epsilon : ℝ =>
      (sheet epsilon - L * epsilon ^ q) / epsilon ^ (q + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, variation x ∂mu)) :=
    hsheet.congr' hsheetIdentity.symm
  have hisolated := isolated_scaled_tsum scaled coefficient cellMajorant
    hcellSum hcellPoint hcellBound
  have hisolated' : Tendsto (fun epsilon : ℝ =>
      isolated epsilon / epsilon ^ (q + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i, coefficient i)) :=
    hisolated.congr' hisolatedIdentity.symm
  exact twoTerm_of_physical_partition q evidence sheet isolated cemetery L
    (∫ x, variation x ∂mu) (∑' i, coefficient i)
    hpartition hsheet' hisolated' hcemetery

#print axioms VPSP.N2GenericTwoTermPhysicalAllocation20260927.sheet_firstVariation_integral
#print axioms VPSP.N2GenericTwoTermPhysicalAllocation20260927.isolated_scaled_tsum
#print axioms VPSP.N2GenericTwoTermPhysicalAllocation20260927.twoTerm_of_physical_partition
#print axioms VPSP.N2GenericTwoTermPhysicalAllocation20260927.twoTerm_of_chartVariation_and_countableDomination

end
end VPSP.N2GenericTwoTermPhysicalAllocation20260927
