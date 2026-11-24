import Research.NoiseSelectedRectification.R7MatrixSoftCutoffLeanAtom

/-!
# Finite soft-cutoff product atom for the R7 fixed-matrix phase family

This module combines scalar soft-cutoff factors over an explicitly supplied
finite index set.  It does not assert that this product is a determinant:
that identification requires a separately formalized diagonalization or
factorization hypothesis.
-/

namespace VPSP.R7MatrixSoftCutoffProductLeanAtom

noncomputable section

open VPSP.R7MatrixSoftCutoffLeanAtom

variable {ι : Type*} [DecidableEq ι]

/-- The finite product of supplied scalar soft-cutoff channels. -/
def spectralSoftCutoffProduct (S : Finset ι) (s : ℝ) (a : ι → ℝ) : ℝ :=
  ∏ i ∈ S, spectralSoftCutoff s (a i)

/-- For factors in the unit interval, the loss of their finite product is at
most the sum of their individual losses. -/
theorem one_sub_prod_le_sum_one_sub (S : Finset ι) (f : ι → ℝ)
    (h_nonneg : ∀ i ∈ S, 0 ≤ f i) (h_le_one : ∀ i ∈ S, f i ≤ 1) :
    1 - ∏ i ∈ S, f i ≤ ∑ i ∈ S, (1 - f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hprod_le_one : ∏ j ∈ S, f j ≤ 1 :=
        Finset.prod_le_one (fun j hj => h_nonneg j (Finset.mem_insert_of_mem hj))
          (fun j hj => h_le_one j (Finset.mem_insert_of_mem hj))
      have hstep : 1 - f i * ∏ j ∈ S, f j ≤
          (1 - f i) + (1 - ∏ j ∈ S, f j) := by
        have hgap : 0 ≤ (1 - f i) * (1 - ∏ j ∈ S, f j) :=
          mul_nonneg (sub_nonneg.mpr (h_le_one i (Finset.mem_insert_self i S)))
            (sub_nonneg.mpr hprod_le_one)
        nlinarith
      calc
        1 - f i * ∏ j ∈ S, f j ≤ (1 - f i) + (1 - ∏ j ∈ S, f j) := hstep
        _ ≤ (1 - f i) + ∑ j ∈ S, (1 - f j) := by
          gcongr
          exact ih (fun j hj => h_nonneg j (Finset.mem_insert_of_mem hj))
            (fun j hj => h_le_one j (Finset.mem_insert_of_mem hj))

/-- A finite product of unit-interval factors is bounded by each factor in
the product. -/
theorem prod_le_factor (S : Finset ι) (f : ι → ℝ)
    (h_nonneg : ∀ i ∈ S, 0 ≤ f i) (h_le_one : ∀ i ∈ S, f i ≤ 1)
    {j : ι} (hj : j ∈ S) :
    ∏ i ∈ S, f i ≤ f j := by
  rw [← Finset.mul_prod_erase S f hj]
  exact mul_le_of_le_one_right (h_nonneg j hj)
    (Finset.prod_le_one (fun i hi => h_nonneg i (Finset.mem_of_mem_erase hi))
      (fun i hi => h_le_one i (Finset.mem_of_mem_erase hi)))

/-- Nonnegative channel parameters give a nonnegative finite soft-cutoff
product. -/
theorem spectralSoftCutoffProduct_nonneg {S : Finset ι} {s : ℝ} {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    0 ≤ spectralSoftCutoffProduct S s a := by
  unfold spectralSoftCutoffProduct
  exact Finset.prod_nonneg fun i hi => spectralSoftCutoff_nonneg (ha i hi)

/-- The finite soft-cutoff product does not exceed one. -/
theorem spectralSoftCutoffProduct_le_one {S : Finset ι} {s : ℝ} {a : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    spectralSoftCutoffProduct S s a ≤ 1 := by
  unfold spectralSoftCutoffProduct
  exact Finset.prod_le_one (fun i hi => spectralSoftCutoff_nonneg (ha i hi))
    (fun i hi => spectralSoftCutoff_le_one (ha i hi))

/-- The total loss of a finite family of nonnegative channels is bounded by
the sum of their one-channel first-order losses. -/
theorem one_sub_spectralSoftCutoffProduct_le_exp_mul_sum {S : Finset ι}
    {s : ℝ} {a : ι → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i) :
    1 - spectralSoftCutoffProduct S s a ≤ Real.exp s * (∑ i ∈ S, a i) / 2 := by
  calc
    1 - spectralSoftCutoffProduct S s a
        ≤ ∑ i ∈ S, (1 - spectralSoftCutoff s (a i)) := by
          apply one_sub_prod_le_sum_one_sub
          · intro i hi
            exact spectralSoftCutoff_nonneg (ha i hi)
          · intro i hi
            exact spectralSoftCutoff_le_one (ha i hi)
    _ ≤ ∑ i ∈ S, (Real.exp s * a i / 2) := by
          gcongr with i hi
          exact one_sub_spectralSoftCutoff_le_exp_mul (ha i hi)
    _ = (∑ i ∈ S, Real.exp s * a i) / 2 := by rw [Finset.sum_div]
    _ = Real.exp s * (∑ i ∈ S, a i) / 2 := by rw [Finset.mul_sum]

/-- Any strictly positive channel controls the complete finite product on the
positive side.  This is a product statement only; it supplies no spectral or
determinant factorization. -/
theorem spectralSoftCutoffProduct_sq_mul_exp_mul_le_one {S : Finset ι}
    {s : ℝ} {a : ι → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i)
    {j : ι} (hj : j ∈ S) (haj : 0 < a j) :
    (spectralSoftCutoffProduct S s a) ^ 2 * (Real.exp s * a j) ≤ 1 := by
  have hprod_nonneg : 0 ≤ spectralSoftCutoffProduct S s a :=
    spectralSoftCutoffProduct_nonneg ha
  have hfactor_nonneg : 0 ≤ spectralSoftCutoff s (a j) :=
    spectralSoftCutoff_nonneg (ha j hj)
  have hprod_le_factor : spectralSoftCutoffProduct S s a ≤ spectralSoftCutoff s (a j) := by
    unfold spectralSoftCutoffProduct
    exact prod_le_factor S (fun i => spectralSoftCutoff s (a i))
      (fun i hi => spectralSoftCutoff_nonneg (ha i hi))
      (fun i hi => spectralSoftCutoff_le_one (ha i hi)) hj
  have hsq : (spectralSoftCutoffProduct S s a) ^ 2 ≤
      (spectralSoftCutoff s (a j)) ^ 2 := by
    exact pow_le_pow_left₀ hprod_nonneg hprod_le_factor 2
  calc
    (spectralSoftCutoffProduct S s a) ^ 2 * (Real.exp s * a j)
        ≤ (spectralSoftCutoff s (a j)) ^ 2 * (Real.exp s * a j) := by
          exact mul_le_mul_of_nonneg_right hsq (mul_nonneg (Real.exp_pos s).le haj.le)
    _ ≤ 1 := spectralSoftCutoff_sq_mul_exp_mul_le_one haj

end

end VPSP.R7MatrixSoftCutoffProductLeanAtom

#print axioms VPSP.R7MatrixSoftCutoffProductLeanAtom.one_sub_prod_le_sum_one_sub
#print axioms VPSP.R7MatrixSoftCutoffProductLeanAtom.one_sub_spectralSoftCutoffProduct_le_exp_mul_sum
#print axioms VPSP.R7MatrixSoftCutoffProductLeanAtom.spectralSoftCutoffProduct_sq_mul_exp_mul_le_one
