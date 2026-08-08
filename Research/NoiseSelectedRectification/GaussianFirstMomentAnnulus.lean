import Research.NoiseSelectedRectification.TranslatedDilatedGaussianMass
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Planar Gaussian first-moment annuli

This file isolates the analytic tail required by the terminal radial-twist
numerator.  The weight

`exp (-a |xi|_2^2) (A |xi|_infinity + B)`

is integrable on the product plane when `a > 0` and `A,B >= 0`.  Its integral
outside the coordinate box `[-R,R]^2` therefore tends to zero as `R -> infinity`.

The final change-of-variables theorem records the exact two-dimensional
Jacobian for `y = x0 + epsilon xi`.  It is deliberately independent of the
radial-twist model.
-/

namespace VPSP.GaussianFirstMomentAnnulus

open Set MeasureTheory Filter Topology
open VPSP.GaussianRadialTwist
open VPSP.TranslatedDilatedGaussianMass

noncomputable section

local instance : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Gaussian first-moment weight in the product plane. -/
def planarGaussianFirstMomentWeight (a A B : ℝ) (ξ : ℝ × ℝ) : ℝ :=
  Real.exp (-a * radiusSquared ξ) * (A * ‖ξ‖ + B)

/-- Tail of the first-moment weight outside the coordinate box. -/
def planarGaussianFirstMomentTail (a A B R : ℝ) : ℝ :=
  ∫ ξ in (xiBox R)ᶜ, planarGaussianFirstMomentWeight a A B ξ ∂volume

theorem planarGaussianFirstMomentWeight_nonneg
    {a A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ξ : ℝ × ℝ) :
    0 ≤ planarGaussianFirstMomentWeight a A B ξ := by
  unfold planarGaussianFirstMomentWeight
  positivity

private theorem integrable_abs_mul_gaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => |x| * Real.exp (-a * x ^ 2)) := by
  have h := (integrable_mul_exp_neg_mul_sq ha).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  change |x * Real.exp (-a * x ^ 2)| = |x| * Real.exp (-a * x ^ 2)
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]

private theorem integrable_planarGaussianProduct {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : ℝ × ℝ =>
      Real.exp (-a * ξ.1 ^ 2) * Real.exp (-a * ξ.2 ^ 2)) volume := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  simpa [Measure.volume_eq_prod] using h0.mul_prod h0

private theorem integrable_planarGaussianFirstCoordinate {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : ℝ × ℝ =>
      (|ξ.1| * Real.exp (-a * ξ.1 ^ 2)) *
        Real.exp (-a * ξ.2 ^ 2)) volume := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  simpa [Measure.volume_eq_prod] using
    (integrable_abs_mul_gaussian ha).mul_prod h0

private theorem integrable_planarGaussianSecondCoordinate {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : ℝ × ℝ =>
      Real.exp (-a * ξ.1 ^ 2) *
        (|ξ.2| * Real.exp (-a * ξ.2 ^ 2))) volume := by
  have h0 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  simpa [Measure.volume_eq_prod] using
    h0.mul_prod (integrable_abs_mul_gaussian ha)

/-- The planar Gaussian with one max-norm moment is integrable. -/
theorem planarGaussianFirstMomentWeight_integrable
    {a A B : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Integrable (planarGaussianFirstMomentWeight a A B) volume := by
  let g0 : ℝ × ℝ → ℝ := fun ξ =>
    Real.exp (-a * ξ.1 ^ 2) * Real.exp (-a * ξ.2 ^ 2)
  let g1 : ℝ × ℝ → ℝ := fun ξ =>
    (|ξ.1| * Real.exp (-a * ξ.1 ^ 2)) * Real.exp (-a * ξ.2 ^ 2)
  let g2 : ℝ × ℝ → ℝ := fun ξ =>
    Real.exp (-a * ξ.1 ^ 2) * (|ξ.2| * Real.exp (-a * ξ.2 ^ 2))
  have hmajorant : Integrable (fun ξ => A * g1 ξ + A * g2 ξ + B * g0 ξ) volume :=
    (((integrable_planarGaussianFirstCoordinate ha).const_mul A).add
      ((integrable_planarGaussianSecondCoordinate ha).const_mul A)).add
      ((integrable_planarGaussianProduct ha).const_mul B)
  apply hmajorant.mono'
  · unfold planarGaussianFirstMomentWeight
    have hcontinuous : Continuous
        (fun ξ : ℝ × ℝ => Real.exp (-a * radiusSquared ξ) *
          (A * ‖ξ‖ + B)) := by
      unfold radiusSquared
      fun_prop
    exact hcontinuous.stronglyMeasurable.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      have hnorm : ‖ξ‖ ≤ |ξ.1| + |ξ.2| := by
        simp only [Prod.norm_def, Real.norm_eq_abs]
        exact max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)
      have hgauss : Real.exp (-a * radiusSquared ξ) =
          Real.exp (-a * ξ.1 ^ 2) * Real.exp (-a * ξ.2 ^ 2) := by
        rw [← Real.exp_add]
        simp [radiusSquared]
        ring_nf
      have hfactor : A * ‖ξ‖ + B ≤ A * (|ξ.1| + |ξ.2|) + B := by
        gcongr
      change ‖Real.exp (-a * radiusSquared ξ) * (A * ‖ξ‖ + B)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg (add_nonneg (mul_nonneg hA (norm_nonneg _)) hB)]
      rw [hgauss]
      dsimp [g0, g1, g2]
      calc
        (Real.exp (-a * ξ.1 ^ 2) * Real.exp (-a * ξ.2 ^ 2)) *
            (A * ‖ξ‖ + B) ≤
          (Real.exp (-a * ξ.1 ^ 2) * Real.exp (-a * ξ.2 ^ 2)) *
            (A * (|ξ.1| + |ξ.2|) + B) :=
              mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ = A * (|ξ.1| * Real.exp (-a * ξ.1 ^ 2) *
              Real.exp (-a * ξ.2 ^ 2)) +
            A * (Real.exp (-a * ξ.1 ^ 2) *
              (|ξ.2| * Real.exp (-a * ξ.2 ^ 2))) +
            B * (Real.exp (-a * ξ.1 ^ 2) * Real.exp (-a * ξ.2 ^ 2)) := by ring

theorem measurableSet_xiBox (R : ℝ) : MeasurableSet (xiBox R) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem xiBox_mono : Monotone xiBox := by
  intro R S hRS ξ hξ
  rcases hξ with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  exact ⟨⟨by linarith, h1u.trans hRS⟩, ⟨by linarith, h2u.trans hRS⟩⟩

theorem iInter_compl_xiBox : (⋂ R : ℝ, (xiBox R)ᶜ) = ∅ := by
  ext ξ
  constructor
  · intro h
    have hbad := mem_iInter.mp h (max |ξ.1| |ξ.2| + 1)
    have hmem : ξ ∈ xiBox (max |ξ.1| |ξ.2| + 1) := by
      constructor
      · constructor <;>
          linarith [le_max_left |ξ.1| |ξ.2|,
            le_abs_self ξ.1, neg_abs_le ξ.1]
      · constructor <;>
          linarith [le_max_right |ξ.1| |ξ.2|,
            le_abs_self ξ.2, neg_abs_le ξ.2]
    exact hbad hmem
  · simp

/-- The explicit first-moment annulus tail tends to zero. -/
theorem planarGaussianFirstMomentTail_tendsto_zero
    {a A B : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Tendsto (planarGaussianFirstMomentTail a A B) atTop (𝓝 0) := by
  have hanti : Antitone (fun R : ℝ => (xiBox R)ᶜ) :=
    fun _ _ h => compl_subset_compl.mpr (xiBox_mono h)
  have ht := tendsto_setIntegral_of_antitone
    (fun R : ℝ => (measurableSet_xiBox R).compl) hanti
    ⟨0, (planarGaussianFirstMomentWeight_integrable ha hA hB).integrableOn⟩
  rw [iInter_compl_xiBox] at ht
  change Tendsto (fun R => ∫ ξ in (xiBox R)ᶜ,
    planarGaussianFirstMomentWeight a A B ξ ∂volume) atTop (𝓝 0)
  simpa using ht

/-- Exact two-dimensional change of variables on the complement of a
translated terminal-scale box. -/
theorem integral_normalized_weight_compl_localBox_eq
    {ε : ℝ} (hε : 0 < ε) (x0 : ℝ × ℝ) (a A B R : ℝ) :
    (∫ y in (localBox x0 ε R)ᶜ,
        planarGaussianFirstMomentWeight a A B
          (ε⁻¹ • (y - x0)) ∂volume) =
      ε ^ 2 * planarGaussianFirstMomentTail a A B R := by
  let h : ℝ × ℝ → ℝ := fun y =>
    (localBox x0 ε R)ᶜ.indicator
      (fun y => planarGaussianFirstMomentWeight a A B
        (ε⁻¹ • (y - x0))) y
  let q : ℝ × ℝ → ℝ := fun u => h (x0 + u)
  have htranslate : (∫ u, q u ∂volume) = ∫ y, h y ∂volume := by
    exact integral_add_left_eq_self h x0
  have hscale := Measure.integral_comp_smul volume q ε
  have hfinrank : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hfinrank] at hscale
  have hinv : |(ε ^ 2)⁻¹| = (ε ^ 2)⁻¹ :=
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))
  rw [hinv, smul_eq_mul] at hscale
  have hscaled : (∫ u, q u ∂volume) =
      ε ^ 2 * ∫ ξ, q (ε • ξ) ∂volume := by
    rw [hscale]
    field_simp [ne_of_gt hε]
  have hpoint : (fun ξ => q (ε • ξ)) =
      (fun ξ => (xiBox R)ᶜ.indicator
        (planarGaussianFirstMomentWeight a A B) ξ) := by
    funext ξ
    have hcoord : ε⁻¹ • ((x0 + ε • ξ) - x0) = ξ := by
      rw [add_sub_cancel_left, inv_smul_smul₀ (ne_of_gt hε)]
    have hmem : x0 + ε • ξ ∈ localBox x0 ε R ↔ ξ ∈ xiBox R :=
      add_smul_mem_localBox_iff hε
    by_cases hξ : ξ ∈ xiBox R
    · have hy : x0 + ε • ξ ∈ localBox x0 ε R := hmem.mpr hξ
      simp [q, h, hξ, hy]
    · have hy : x0 + ε • ξ ∉ localBox x0 ε R := fun h' => hξ (hmem.mp h')
      simp only [q, h, hy, hξ, mem_compl_iff, not_false_eq_true,
        indicator_of_mem, add_sub_cancel_left]
      rw [inv_smul_smul₀ (ne_of_gt hε)]
  rw [← integral_indicator (measurableSet_localBox x0 ε R).compl]
  change (∫ y, h y ∂volume) = _
  rw [← htranslate, hscaled, hpoint]
  rw [integral_indicator (measurableSet_xiBox R).compl]
  rfl

end

end VPSP.GaussianFirstMomentAnnulus

#print axioms VPSP.GaussianFirstMomentAnnulus.planarGaussianFirstMomentWeight_integrable
#print axioms VPSP.GaussianFirstMomentAnnulus.planarGaussianFirstMomentTail_tendsto_zero
#print axioms VPSP.GaussianFirstMomentAnnulus.integral_normalized_weight_compl_localBox_eq
