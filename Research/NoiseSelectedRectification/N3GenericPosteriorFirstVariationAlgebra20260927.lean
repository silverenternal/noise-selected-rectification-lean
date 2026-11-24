import Research.NoiseSelectedRectification.N2GenericRarePosteriorPhysicalAllocation20260927

/-! First-order normalized posterior correction from two *genuine*
unnormalized numerator/evidence expansions. The weighted numerator premise is
not supplied here. -/

namespace VPSP.N3GenericPosteriorFirstVariationAlgebra20260927

open Filter Topology
open VPSP.N2GenericRarePosteriorPhysicalAllocation20260927

noncomputable section

/-- Bayes normalization converts the weighted numerator's second coefficient
`B` and evidence's second coefficient `A` into `B/L - A*N/L²`.
The first-order numerator coefficient `N` is unnormalized. -/
theorem posterior_firstVariation_of_twoTerm_numerator_and_evidence
    (evidence numerator : ℝ → ℝ) (L A N B : ℝ) (hL : 0 < L)
    (hE : Tendsto (fun ε : ℝ =>
      (evidence ε - L * ε - A * ε ^ 2) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hN : Tendsto (fun ε : ℝ =>
      (numerator ε - N * ε - B * ε ^ 2) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε : ℝ =>
      ((numerator ε / evidence ε) - N / L) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (B / L - A * N / L ^ 2)) := by
  have hEfirst : Tendsto (fun ε : ℝ => evidence ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hE' : Tendsto (fun epsilon : ℝ =>
        (evidence epsilon - L * epsilon ^ 1 - A * epsilon ^ (1 + 1)) /
          epsilon ^ (1 + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [pow_one, Nat.reduceAdd] using hE
    simpa only [pow_one] using
      (leadingEvidence_of_twoTerm 1 evidence L A hE')
  have hErem : Tendsto (fun ε : ℝ =>
      (evidence ε - L * ε) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    have h := hE.add_const A
    have heq : (fun ε : ℝ =>
        (evidence ε - L * ε) / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => (evidence ε - L * ε - A * ε ^ 2) / ε ^ 2 + A) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεnz : ε ≠ 0 := ne_of_gt hε
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero _ hεnz
      have hcancel : A * ε ^ 2 / ε ^ 2 = A := by
        field_simp [hεnz, hε2]
      calc
        (evidence ε - L * ε) / ε ^ 2 =
            (evidence ε - L * ε - A * ε ^ 2) / ε ^ 2 +
              A * ε ^ 2 / ε ^ 2 := by ring
        _ = _ := by rw [hcancel]
    simpa only [zero_add] using h.congr' heq.symm
  have hNrem : Tendsto (fun ε : ℝ =>
      (numerator ε - N * ε) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    have h := hN.add_const B
    have heq : (fun ε : ℝ =>
        (numerator ε - N * ε) / ε ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => (numerator ε - N * ε - B * ε ^ 2) / ε ^ 2 + B) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεnz : ε ≠ 0 := ne_of_gt hε
      have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero _ hεnz
      have hcancel : B * ε ^ 2 / ε ^ 2 = B := by
        field_simp [hεnz, hε2]
      calc
        (numerator ε - N * ε) / ε ^ 2 =
            (numerator ε - N * ε - B * ε ^ 2) / ε ^ 2 +
              B * ε ^ 2 / ε ^ 2 := by ring
        _ = _ := by rw [hcancel]
    simpa only [zero_add] using h.congr' heq.symm
  have hratio : Tendsto (fun ε : ℝ =>
      (L * ((numerator ε - N * ε) / ε ^ 2) -
        N * ((evidence ε - L * ε) / ε ^ 2)) /
          (L * (evidence ε / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((L * B - N * A) / (L * L))) := by
    exact ((hNrem.const_mul L).sub (hErem.const_mul N)).div
      (hEfirst.const_mul L) (by positivity)
  have hidentity : (fun ε : ℝ =>
      ((numerator ε / evidence ε) - N / L) / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε =>
        (L * ((numerator ε - N * ε) / ε ^ 2) -
          N * ((evidence ε - L * ε) / ε ^ 2)) /
            (L * (evidence ε / ε))) := by
    filter_upwards [self_mem_nhdsWithin,
      hEfirst.eventually_ne hL.ne'] with ε hε hEnz
    have hεnz : ε ≠ 0 := hε.ne'
    have hEε : evidence ε ≠ 0 := by
      intro hzero
      simp [hzero] at hEnz
    field_simp [hεnz, hEε, hL.ne']
    ring
  have hformula : (L * B - N * A) / (L * L) =
      B / L - A * N / L ^ 2 := by
    field_simp [hL.ne']
  rw [← hformula]
  exact hratio.congr' hidentity.symm

end
end VPSP.N3GenericPosteriorFirstVariationAlgebra20260927

#print axioms VPSP.N3GenericPosteriorFirstVariationAlgebra20260927.posterior_firstVariation_of_twoTerm_numerator_and_evidence
