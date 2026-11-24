import Research.NoiseSelectedRectification.N2GenericTwoTermPhysicalAllocation20260927

/-! Rare posterior mass for the same physical allocation used in the
mixed-codimension two-term evidence theorem. -/

namespace VPSP.N2GenericRarePosteriorPhysicalAllocation20260927

open Filter MeasureTheory Topology
open VPSP.N2GenericTwoTermPhysicalAllocation20260927

noncomputable section

/-- A second-order evidence expansion implies its leading coefficient,
without a second independent evidence assumption. -/
theorem leadingEvidence_of_twoTerm
    (q : ℕ) (evidence : ℝ → ℝ) (L C : ℝ)
    (hfull : Tendsto (fun epsilon : ℝ =>
      (evidence epsilon - L * epsilon ^ q - C * epsilon ^ (q + 1)) /
        epsilon ^ (q + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun epsilon : ℝ => evidence epsilon / epsilon ^ q)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have heps : Tendsto (fun epsilon : ℝ => epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left inf_le_left
  have h := (heps.mul (hfull.add_const C)).add_const L
  have hid : (fun epsilon : ℝ => evidence epsilon / epsilon ^ q)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon : ℝ => epsilon *
        ((evidence epsilon - L * epsilon ^ q - C * epsilon ^ (q + 1)) /
          epsilon ^ (q + 1) + C) + L) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have hne : epsilon ≠ 0 := ne_of_gt hepsilon
    have hpow : epsilon ^ q ≠ 0 := pow_ne_zero _ hne
    have hpow' : epsilon ^ (q + 1) ≠ 0 := pow_ne_zero _ hne
    field_simp [hpow, hpow']
    ring
  simpa using h.congr' hid.symm

/-- Posterior rare mass from its actual event numerator and the evidence
expansion of the same physical partition. The ratio hypothesis is the
Bayes-normalization obligation. -/
theorem rarePosteriorRate_of_physical_partition
    (q : ℕ) (evidence sheet isolated cemetery posteriorMass : ℝ → ℝ)
    (L B A : ℝ) (hL : 0 < L)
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
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hBayes : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      posteriorMass epsilon = isolated epsilon / evidence epsilon) :
    Tendsto (fun epsilon : ℝ => posteriorMass epsilon / epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 (A / L)) := by
  have hfull := twoTerm_of_physical_partition q evidence sheet isolated cemetery
    L B A hpartition hsheet hisolated hcemetery
  have hleading := leadingEvidence_of_twoTerm q evidence L (B + A) hfull
  have hratio := hisolated.div hleading (ne_of_gt hL)
  have hid : (fun epsilon : ℝ => posteriorMass epsilon / epsilon)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun epsilon : ℝ =>
        (isolated epsilon / epsilon ^ (q + 1)) /
          (evidence epsilon / epsilon ^ q)) := by
    filter_upwards [hBayes, self_mem_nhdsWithin,
      hleading.eventually_ne (ne_of_gt hL)] with epsilon hposterior hepsilon hden
    have heps : epsilon ≠ 0 := ne_of_gt hepsilon
    have hpow : epsilon ^ q ≠ 0 := pow_ne_zero _ heps
    have hpow' : epsilon ^ (q + 1) ≠ 0 := pow_ne_zero _ heps
    have hevidence : evidence epsilon ≠ 0 := by
      intro hz
      simp [hz] at hden
    rw [hposterior]
    field_simp [heps, hpow, hpow', hevidence]
    simp only [pow_succ]
    ring
  exact hratio.congr' hid.symm

/-- The analytic chart/Tannery version directly accepts normal-coordinate
integrands and actual physical cell masses. -/
theorem rarePosteriorRate_of_chartVariation_and_countableDomination
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (q : ℕ) (evidence sheet isolated cemetery posteriorMass : ℝ → ℝ)
    (L : ℝ) (hL : 0 < L)
    (quotient : ℝ → X → ℝ) (variation majorant : X → ℝ)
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
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hBayes : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      posteriorMass epsilon = isolated epsilon / evidence epsilon) :
    Tendsto (fun epsilon : ℝ => posteriorMass epsilon / epsilon)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑' i, coefficient i) / L)) := by
  have hsheet := sheet_firstVariation_integral mu quotient variation majorant
    hmeas hvariationBound hmajorantInt hvariation
  have hsheet' := hsheet.congr' hsheetIdentity.symm
  have hisolated := isolated_scaled_tsum scaled coefficient cellMajorant
    hcellSum hcellPoint hcellBound
  have hisolated' := hisolated.congr' hisolatedIdentity.symm
  exact rarePosteriorRate_of_physical_partition q evidence sheet isolated cemetery
    posteriorMass L (∫ x, variation x ∂mu) (∑' i, coefficient i) hL
    hpartition hsheet' hisolated' hcemetery hBayes

theorem rarePosteriorRate_pos (L A : ℝ) (hL : 0 < L) (hA : 0 < A) :
    0 < A / L := div_pos hA hL

#print axioms VPSP.N2GenericRarePosteriorPhysicalAllocation20260927.leadingEvidence_of_twoTerm
#print axioms VPSP.N2GenericRarePosteriorPhysicalAllocation20260927.rarePosteriorRate_of_physical_partition
#print axioms VPSP.N2GenericRarePosteriorPhysicalAllocation20260927.rarePosteriorRate_of_chartVariation_and_countableDomination

end
end VPSP.N2GenericRarePosteriorPhysicalAllocation20260927
