import Research.NoiseSelectedRectification.GaussianLinearSkewMultiplier

/-!
# First-Hermite polar/Hodge splitting

Linear perturbations of the identity split into symmetric (gradient/Brenier)
and skew-symmetric (Gaussian-divergence-free/rearrangement) modes.  This file
defines the finite-noise linear update predicted by the Gaussian endpoint
calculation and proves, in every finite dimension, that it fixes the symmetric
part and multiplies the skew part by the strict scalar contraction from
`GaussianLinearSkewMultiplier`.

The identification of this matrix update with the Fréchet derivative of the
full rectification operator remains an explicit analytic boundary.
-/

namespace VPSP.GaussianFirstHermiteHodge

open GaussianLinearSkewMultiplier

variable {ι : Type*}

noncomputable def symPart (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (H + H.transpose)

noncomputable def skewPart (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (H - H.transpose)

noncomputable def firstHermiteUpdate (r : ℝ) (H : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  symPart H + skewMultiplier r • skewPart H

theorem symPart_add_skewPart (H : Matrix ι ι ℝ) :
    symPart H + skewPart H = H := by
  ext i j
  simp [symPart, skewPart]
  ring

theorem symPart_transpose (H : Matrix ι ι ℝ) :
    (symPart H).transpose = symPart H := by
  ext i j
  simp [symPart]
  ring

theorem skewPart_transpose (H : Matrix ι ι ℝ) :
    (skewPart H).transpose = -skewPart H := by
  ext i j
  simp [skewPart]
  ring

theorem symPart_firstHermiteUpdate (r : ℝ) (H : Matrix ι ι ℝ) :
    symPart (firstHermiteUpdate r H) = symPart H := by
  ext i j
  simp [symPart, skewPart, firstHermiteUpdate]
  ring

theorem skewPart_firstHermiteUpdate (r : ℝ) (H : Matrix ι ι ℝ) :
    skewPart (firstHermiteUpdate r H) = skewMultiplier r • skewPart H := by
  ext i j
  simp [symPart, skewPart, firstHermiteUpdate]
  ring

theorem firstHermiteUpdate_of_symmetric (r : ℝ) (H : Matrix ι ι ℝ)
    (hH : H.transpose = H) :
    firstHermiteUpdate r H = H := by
  have hsym : symPart H = H := by
    rw [symPart, hH]
    module
  have hskew : skewPart H = 0 := by
    rw [skewPart, hH]
    module
  rw [firstHermiteUpdate, hsym, hskew, smul_zero, add_zero]

theorem firstHermiteUpdate_of_skew (r : ℝ) (H : Matrix ι ι ℝ)
    (hH : H.transpose = -H) :
    firstHermiteUpdate r H = skewMultiplier r • H := by
  have hsym : symPart H = 0 := by
    rw [symPart, hH]
    module
  have hskew : skewPart H = H := by
    rw [skewPart, hH]
    module
  rw [firstHermiteUpdate, hsym, hskew, zero_add]

theorem firstHermiteUpdate_eq_symPart_add_contracting_skew
    (r : ℝ) (H : Matrix ι ι ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    firstHermiteUpdate r H = symPart H + skewMultiplier r • skewPart H ∧
      skewMultiplier r ∈ Set.Ioo 0 1 :=
  ⟨rfl, skewMultiplier_mem_Ioo r hr0 hr1⟩

end VPSP.GaussianFirstHermiteHodge

#print axioms VPSP.GaussianFirstHermiteHodge.symPart_add_skewPart
#print axioms VPSP.GaussianFirstHermiteHodge.symPart_firstHermiteUpdate
#print axioms VPSP.GaussianFirstHermiteHodge.skewPart_firstHermiteUpdate
#print axioms VPSP.GaussianFirstHermiteHodge.firstHermiteUpdate_of_symmetric
#print axioms VPSP.GaussianFirstHermiteHodge.firstHermiteUpdate_of_skew
