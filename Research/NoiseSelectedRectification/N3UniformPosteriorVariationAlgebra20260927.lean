import Research.NoiseSelectedRectification.N3GenericPosteriorFirstVariationAlgebra20260927

/-! An exact error identity for a family of first posterior variations.
The test index may be an entire bounded-Lipschitz class. This algebra does
not assert that the required uniform numerator remainder has been proved. -/

namespace VPSP.N3UniformPosteriorVariationAlgebra20260927

open Filter Topology

noncomputable section

/-- The first-variation error for each test is exactly a sum of three
remainders: numerator, evidence, and the changing normalizing denominator.
This form keeps all coefficients visible for later uniform estimates. -/
theorem posterior_firstVariation_error_identity
    {ι : Type*} (evidence : ℝ → ℝ) (numerator : ℝ → ι → ℝ)
    (N B : ι → ℝ) (L A ε : ℝ) (i : ι)
    (hε : ε ≠ 0) (hL : L ≠ 0) (hE : evidence ε ≠ 0) :
    (((numerator ε i / evidence ε - N i / L) / ε) -
      (B i / L - A * N i / L ^ 2)) =
      (L ^ 2 * ((numerator ε i - N i * ε - B i * ε ^ 2) / ε ^ 2) -
        L * N i * ((evidence ε - L * ε - A * ε ^ 2) / ε ^ 2) +
        (L * B i - N i * A) * (L - evidence ε / ε)) /
        (L ^ 2 * (evidence ε / ε)) := by
  field_simp [hε, hL, hE]
  ring

/-- A single numerical remainder envelope works for an entire test class
once its first two numerator coefficients and numerator remainders share
bounds. The evidence remainder and denominator deviation are scalar. -/
theorem posterior_firstVariation_error_bound
    (L A M δ γ x rn re N B : ℝ)
    (hL : 0 < L) (hM : 0 ≤ M)
    (hx : 0 < x)
    (hN : |N| ≤ M) (hB : |B| ≤ M)
    (hrn : |rn| ≤ δ) (hre : |re| ≤ δ)
    (hden : |L - x| ≤ γ) :
    |(L ^ 2 * rn - L * N * re + (L * B - N * A) * (L - x)) /
        (L ^ 2 * x)| ≤
      (L ^ 2 * δ + L * M * δ + (L * M + M * |A|) * γ) /
        (L ^ 2 * x) := by
  have hL0 : 0 ≤ L := hL.le
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have hC : |L * B - N * A| ≤ L * M + M * |A| := by
    calc
      |L * B - N * A| ≤ |L * B| + |N * A| := abs_sub _ _
      _ = L * |B| + |N| * |A| := by rw [abs_mul, abs_mul, abs_of_pos hL]
      _ ≤ L * M + M * |A| := by
        exact add_le_add (mul_le_mul_of_nonneg_left hB hL0)
          (mul_le_mul_of_nonneg_right hN (abs_nonneg A))
  have hC0 : 0 ≤ L * M + M * |A| := by positivity
  have h1 : |L ^ 2 * rn| ≤ L ^ 2 * δ := by
    rw [abs_mul, abs_of_nonneg hL2]
    exact mul_le_mul_of_nonneg_left hrn hL2
  have h2 : |L * N * re| ≤ L * M * δ := by
    rw [abs_mul, abs_mul, abs_of_pos hL]
    calc
      L * |N| * |re| ≤ L * M * |re| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hN hL0) (abs_nonneg re)
      _ ≤ L * M * δ := mul_le_mul_of_nonneg_left hre (by positivity)
  have h3 : |(L * B - N * A) * (L - x)| ≤
      (L * M + M * |A|) * γ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hC (abs_nonneg (L - x))).trans
      (mul_le_mul_of_nonneg_left hden hC0)
  have hnum : |L ^ 2 * rn - L * N * re +
      (L * B - N * A) * (L - x)| ≤
      L ^ 2 * δ + L * M * δ + (L * M + M * |A|) * γ := by
    calc
      _ ≤ |L ^ 2 * rn - L * N * re| +
          |(L * B - N * A) * (L - x)| := abs_add_le _ _
      _ ≤ |L ^ 2 * rn| + |L * N * re| +
          |(L * B - N * A) * (L - x)| := by
            linarith [abs_sub (L ^ 2 * rn) (L * N * re)]
      _ ≤ _ := by linarith
  rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hL) hx)]
  exact div_le_div_of_nonneg_right hnum (mul_pos (sq_pos_of_pos hL) hx).le

#print axioms posterior_firstVariation_error_bound

/-- A genuinely uniform first posterior variation follows once the *actual*
numerator has a uniform second-order remainder over the test family.
The hypotheses deliberately retain that substantive analytic obligation. -/
theorem posterior_firstVariation_uniform_of_uniform_twoTerm
    {ι : Type*} (evidence : ℝ → ℝ) (numerator : ℝ → ι → ℝ)
    (N B : ι → ℝ) (L A M : ℝ) (δ : ℝ → ℝ)
    (hL : 0 < L) (hM : 0 ≤ M)
    (hcoeff : ∀ i, |N i| ≤ M ∧ |B i| ≤ M)
    (hEfirst : Tendsto (fun ε : ℝ => evidence ε / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hδ : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hErem : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |(evidence ε - L * ε - A * ε ^ 2) / ε ^ 2| ≤ δ ε)
    (hNrem : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      |(numerator ε i - N i * ε - B i * ε ^ 2) / ε ^ 2| ≤ δ ε)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ i,
      |(((numerator ε i / evidence ε - N i / L) / ε) -
        (B i / L - A * N i / L ^ 2))| < η := by
  let x : ℝ → ℝ := fun ε => evidence ε / ε
  let γ : ℝ → ℝ := fun ε => |L - x ε|
  let R : ℝ → ℝ := fun ε =>
    (L ^ 2 * δ ε + L * M * δ ε + (L * M + M * |A|) * γ ε) /
      (L ^ 2 * x ε)
  have hx : Tendsto x (𝓝[>] (0 : ℝ)) (𝓝 L) := hEfirst
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub := ((tendsto_const_nhds (x := L)).sub hx).abs
    simpa [γ, sub_self] using hsub
  have hnum : Tendsto (fun ε : ℝ =>
      (L ^ 2 + L * M) * δ ε + (L * M + M * |A|) * γ ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hδ.const_mul (L ^ 2 + L * M)).add
      (hγ.const_mul (L * M + M * |A|))
  have hR : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hnum.div (hx.const_mul (L ^ 2))
      (by have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL; positivity)
    have heq :
        ((fun ε : ℝ => (L ^ 2 + L * M) * δ ε +
          (L * M + M * |A|) * γ ε) /
          (fun ε : ℝ => L ^ 2 * x ε)) =
        (fun ε : ℝ => ((L ^ 2 + L * M) * δ ε +
          (L * M + M * |A|) * γ ε) / (L ^ 2 * x ε)) := by
      funext ε
      rfl
    rw [heq] at h
    simpa only [R, add_mul, zero_div] using h
  have hxpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < x ε :=
    hx.eventually (isOpen_Ioi.mem_nhds hL)
  have hRsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), R ε < η :=
    hR.eventually (Iio_mem_nhds hη)
  filter_upwards [self_mem_nhdsWithin, hxpos, hErem, hNrem, hRsmall]
    with ε hε hxε he hn hsmall
  intro i
  have hεnz : ε ≠ 0 := hε.ne'
  have hEnz : evidence ε ≠ 0 := by
    intro hzero
    simp [x, hzero] at hxε
  rw [posterior_firstVariation_error_identity evidence numerator N B L A ε i
    hεnz hL.ne' hEnz]
  exact (posterior_firstVariation_error_bound L A M (δ ε) (γ ε)
    (x ε) ((numerator ε i - N i * ε - B i * ε ^ 2) / ε ^ 2)
    ((evidence ε - L * ε - A * ε ^ 2) / ε ^ 2)
    (N i) (B i) hL hM hxε (hcoeff i).1 (hcoeff i).2
    (hn i) he (le_refl _)).trans_lt hsmall

#print axioms posterior_firstVariation_uniform_of_uniform_twoTerm

#print axioms posterior_firstVariation_error_identity

end
end VPSP.N3UniformPosteriorVariationAlgebra20260927
