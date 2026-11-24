import Mathlib

/-!
# Branch-fixed-matrix polynomial-phase sign algebra

This module checks only the finite algebra of the two positive inverse-
determinant weights in the branch-fixed-matrix R7 family.  It does not assert
matrix determinant identities, Gaussian integration, cutoff asymptotics, or
total-variation convergence.
-/

namespace VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

noncomputable section

/-- Normalized positive-branch mass from two positive branch weights. -/
def positiveSignMass (aPlus aMinus : ℝ) : ℝ := aPlus / (aPlus + aMinus)

/-- Normalized negative-branch mass from two positive branch weights. -/
def negativeSignMass (aPlus aMinus : ℝ) : ℝ := aMinus / (aPlus + aMinus)

theorem branch_weight_sum_one {aPlus aMinus : ℝ} (hPlus : 0 < aPlus)
    (hMinus : 0 < aMinus) :
    positiveSignMass aPlus aMinus + negativeSignMass aPlus aMinus = 1 := by
  have hden : aPlus + aMinus ≠ 0 := ne_of_gt (add_pos hPlus hMinus)
  unfold positiveSignMass negativeSignMass
  field_simp

theorem positive_sign_mass_pos {aPlus aMinus : ℝ} (hPlus : 0 < aPlus)
    (hMinus : 0 < aMinus) : 0 < positiveSignMass aPlus aMinus := by
  unfold positiveSignMass
  exact div_pos hPlus (add_pos hPlus hMinus)

theorem negative_sign_mass_pos {aPlus aMinus : ℝ} (hPlus : 0 < aPlus)
    (hMinus : 0 < aMinus) : 0 < negativeSignMass aPlus aMinus := by
  unfold negativeSignMass
  exact div_pos hMinus (add_pos hPlus hMinus)

theorem fair_sign_iff_equal_weights {aPlus aMinus : ℝ} (hPlus : 0 < aPlus)
    (hMinus : 0 < aMinus) :
    positiveSignMass aPlus aMinus = 1 / 2 ↔ aPlus = aMinus := by
  have hden : 0 < aPlus + aMinus := add_pos hPlus hMinus
  unfold positiveSignMass
  constructor
  · intro h
    have h' := (div_eq_iff hden.ne').mp h
    nlinarith
  · intro h
    rw [h]
    field_simp
    norm_num

/-- The inverse determinant weight induced by the scalar matrix `2 I_d`. -/
def doubledIdentityWeight (d : ℕ) : ℝ := ((2 : ℝ) ^ d)⁻¹

theorem doubledIdentityWeight_pos (d : ℕ) : 0 < doubledIdentityWeight d := by
  unfold doubledIdentityWeight
  positivity

theorem doubledIdentityWeight_ne_one {d : ℕ} (hd : 0 < d) :
    doubledIdentityWeight d ≠ 1 := by
  intro h
  have hpowpos : 0 < (2 : ℝ) ^ d := by positivity
  have hpowne : (2 : ℝ) ^ d ≠ 0 := ne_of_gt hpowpos
  have hmul := congrArg (fun z : ℝ => z * (2 : ℝ) ^ d) h
  dsimp [doubledIdentityWeight] at hmul
  field_simp [hpowne] at hmul
  have hpowgt : 1 < (2 : ℝ) ^ d := by
    exact one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hd)
  linarith

theorem doubledIdentity_positive_mass_not_fair {d : ℕ} (hd : 0 < d) :
    positiveSignMass (doubledIdentityWeight d) 1 ≠ 1 / 2 := by
  intro h
  have hweights := (fair_sign_iff_equal_weights
    (doubledIdentityWeight_pos d) (by norm_num : (0 : ℝ) < 1)).mp h
  exact doubledIdentityWeight_ne_one hd hweights

/-- Sum of an `Fin n` indexed family of positive real branch weights. -/
def branchWeightSum {n : ℕ} (w : Fin n → ℝ) : ℝ := ∑ i, w i

/-- The normalised mass of the `i`-th branch in an `n`-branch family of
positive weights. -/
def branchMass {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  w i / branchWeightSum w

lemma fin_univ_nonempty {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.univ_nonempty

/-- All `n` branch masses share the same denominator, hence the constant
`1/n` characterisation of "fair" is uniform across indices. -/
theorem branchMass_eq_iff_eq_of_n {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ) (hpos : ∀ i, 0 < w i) (i j : Fin n) :
    branchMass w i = branchMass w j ↔ w i = w j := by
  have hsum : 0 < ∑ k, w k :=
    Finset.sum_pos (fun k _ => hpos k) (fin_univ_nonempty hn)
  have hsumne : ∑ k, w k ≠ 0 := ne_of_gt hsum
  unfold branchMass branchWeightSum
  constructor
  · intro h
    have hmul := (div_eq_div_iff hsumne hsumne).mp h
    have hsub : (w i - w j) * (∑ k, w k) = 0 := by linarith
    have : w i - w j = 0 := by
      exact (mul_eq_zero.mp hsub).resolve_right hsumne
    linarith
  · intro h
    rw [h]

/-- The `i`-th branch mass equals `1/n` exactly when the `i`-th weight equals
the common weight `totalWeight / n`.  This is the `n`-branch analogue of
`fair_sign_iff_equal_weights`. -/
theorem branchMass_eq_one_div_n_iff_weight_eq_total_div_n
    {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ) (hpos : ∀ i, 0 < w i) (i : Fin n) :
    branchMass w i = 1 / (n : ℝ) ↔
      w i = (branchWeightSum w) / (n : ℝ) := by
  have hsum : 0 < ∑ k, w k :=
    Finset.sum_pos (fun k _ => hpos k) (fin_univ_nonempty hn)
  have hsumne : ∑ k, w k ≠ 0 := ne_of_gt hsum
  have hnn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  unfold branchMass branchWeightSum
  constructor
  · intro h
    -- h : (w i) / (∑ k, w k) = 1 / ↑n  =>  (w i) * ↑n = (∑ k, w k)
    have h' : w i * (n : ℝ) = ∑ k, w k := by
      rw [div_eq_div_iff hsumne hnn] at h
      linarith
    have h'' : w i = (∑ k, w k) / (n : ℝ) := by
      rw [← h', div_eq_mul_inv]
      field_simp [hnn]
    exact h''
  · intro h
    rw [h]
    field_simp [hsumne, hnn]

/-- A sufficient condition: if every weight equals the common total divided
by `n`, then the mass of every branch is exactly `1/n`. -/
theorem branchMass_eq_one_div_n_of_uniform_weights
    {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ) (hpos : ∀ i, 0 < w i)
    (huni : ∀ i, w i = (branchWeightSum w) / (n : ℝ)) (i : Fin n) :
    branchMass w i = 1 / (n : ℝ) := by
  exact (branchMass_eq_one_div_n_iff_weight_eq_total_div_n hn w hpos i).mpr
    (huni i)

/-- The `n` branch masses sum to one. -/
theorem branchMass_sum_one {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hpos : ∀ i, 0 < w i) :
    ∑ i, branchMass w i = 1 := by
  have hsum : 0 < ∑ k, w k :=
    Finset.sum_pos (fun k _ => hpos k) (fin_univ_nonempty hn)
  have hsumne : ∑ k, w k ≠ 0 := ne_of_gt hsum
  unfold branchMass
  rw [← Finset.sum_div]
  exact div_self hsumne

/-- The explicit three-branch version of `branchMass`. -/
def threeBranchMass (a b c : ℝ) (i : Fin 3) : ℝ :=
  match i with
  | 0 => a / (a + b + c)
  | 1 => b / (a + b + c)
  | 2 => c / (a + b + c)

theorem threeBranchMass_sum_one {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    threeBranchMass a b c 0 + threeBranchMass a b c 1 +
      threeBranchMass a b c 2 = 1 := by
  unfold threeBranchMass
  have hsum : 0 < a + b + c := by positivity
  have hsumne : a + b + c ≠ 0 := ne_of_gt hsum
  field_simp [hsumne, ha.ne', hb.ne', hc.ne']

theorem threeBranchMass_eq_one_third_iff_weight_eq {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    threeBranchMass a b c 0 = 1 / 3 ↔ a = (a + b + c) / 3 := by
  have hsum : 0 < a + b + c := by positivity
  have hsumne : a + b + c ≠ 0 := ne_of_gt hsum
  have hone : (1 / 3 : ℝ) = (3 : ℝ)⁻¹ := by norm_num
  constructor
  · intro h
    rw [threeBranchMass] at h
    -- h : a / (a + b + c) = 1 / 3
    -- We need: a = (a + b + c) / 3
    -- Equivalent: a * 3 = a + b + c (since 3 ≠ 0)
    have hne3 : (3 : ℝ) ≠ 0 := by norm_num
    rw [div_eq_div_iff hsumne hne3] at h
    -- h : a * 3 = 1 * (a + b + c)
    linarith
  · intro h
    rw [threeBranchMass]
    -- goal: a / (a + b + c) = 1 / 3
    -- from h : a = (a + b + c) / 3, substitute h into the goal
    rw [h, div_eq_mul_inv]
    -- goal: (a + b + c) * 3⁻¹ / (a + b + c) = 3⁻¹
    field_simp [hsumne, hsumne.symm]
    linarith

end

end VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms

#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.branch_weight_sum_one
#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.fair_sign_iff_equal_weights
#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.doubledIdentityWeight_ne_one
#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.doubledIdentity_positive_mass_not_fair
#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.branchMass_eq_iff_eq_of_n
#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.branchMass_eq_one_div_n_iff_weight_eq_total_div_n
#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.branchMass_eq_one_div_n_of_uniform_weights
#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.branchMass_sum_one
#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.threeBranchMass_sum_one
#print axioms VPSP.R7BranchFixedMatrixPolynomialPhaseLeanAtoms.threeBranchMass_eq_one_third_iff_weight_eq
