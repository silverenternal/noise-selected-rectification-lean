import Research.NoiseSelectedRectification.R7TargetSquareAnnulusExhaustion20260923

/-!
# R7 target normal-window measure exhaustion

For the *fixed* target density with normal coordinate window `univ`, restricting
that density to `ℝ × [-n,n]` is exactly the target joint density constructed
with the finite window `[-n,n]`.  Consequently those finite target measures
converge setwise on every Borel event to the explicitly defined unbounded
window target measure.  This is continuity from below for one raw density
measure; it states neither posterior convergence nor total-variation
convergence.
-/
namespace VPSP.R7TargetNormalWindowMeasureExhaustion20260923

open Filter MeasureTheory Set Topology
open VPSP.R7TargetSquareAnnulusExhaustion20260923
open VPSP.R7TargetBindDensityBridge20260923
open VPSP.R7SkewBindConditionalTransport20260923
noncomputable section

/-- The target-space counterpart of the normal-coordinate interval `[-n,n]`. -/
def r7TargetNormalWindowNatSet (n : ℕ) : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Icc (-(n : ℝ)) n

lemma measurableSet_r7TargetNormalWindowNatSet (n : ℕ) :
    MeasurableSet (r7TargetNormalWindowNatSet n) :=
  MeasurableSet.univ.prod measurableSet_Icc

lemma monotone_r7TargetNormalWindowNatSet : Monotone r7TargetNormalWindowNatSet := by
  intro m n hmn z hz
  rcases hz with ⟨-, hz⟩
  refine ⟨Set.mem_univ _, ?_⟩
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact ⟨(neg_le_neg hmn').trans hz.1, hz.2.trans hmn'⟩

lemma iUnion_r7TargetNormalWindowNatSet :
    ⋃ n : ℕ, r7TargetNormalWindowNatSet n = Set.univ := by
  apply eq_univ_of_forall
  intro z
  rcases exists_nat_ge |z.2| with ⟨n, hn⟩
  refine Set.mem_iUnion.mpr ⟨n, Set.mem_univ _, ?_⟩
  exact ⟨(neg_le_neg hn).trans (neg_abs_le _), (le_abs_self _).trans hn⟩

lemma r7TargetJointDensity_normalWindowNat_eq_indicator_univ
    (L beta : ℝ) (n : ℕ) :
    r7TargetJointDensity L beta (Icc (-(n : ℝ)) n) =
      (r7TargetNormalWindowNatSet n).indicator (r7TargetJointDensity L beta Set.univ) := by
  funext z
  unfold r7TargetJointDensity r7TargetDensity r7TargetNormalWindowNatSet
  by_cases hz : z.2 ∈ Icc (-(n : ℝ)) n
  · simp [hz]
  · simp [hz]

/-- A finite target normal-window density is the restriction of the target
joint density with `J = univ` to its target-space normal window. -/
theorem r7TargetJointMeasure_normalWindowNat_eq_restrict_univ
    (L beta : ℝ) (n : ℕ) :
    r7TargetJointMeasure L beta (Icc (-(n : ℝ)) n) =
      (r7TargetJointMeasure L beta Set.univ).restrict (r7TargetNormalWindowNatSet n) := by
  unfold r7TargetJointMeasure
  rw [r7TargetJointDensity_normalWindowNat_eq_indicator_univ]
  rw [withDensity_indicator (measurableSet_r7TargetNormalWindowNatSet n)]
  rw [restrict_withDensity (measurableSet_r7TargetNormalWindowNatSet n)]

/-- Setwise continuity from below of finite target normal-coordinate windows.
The event is explicitly required Borel because the target measure is a Borel
measure. -/
theorem tendsto_r7TargetJointMeasure_normalWindowNat_apply
    (L beta : ℝ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    Tendsto
      (fun n : ℕ => (r7TargetJointMeasure L beta (Icc (-(n : ℝ)) n)) s)
      atTop
      (𝓝 ((r7TargetJointMeasure L beta Set.univ) s)) := by
  let μ : Measure (ℝ × ℝ) := r7TargetJointMeasure L beta Set.univ
  have hlim := MeasureTheory.tendsto_measure_iUnion_atTop
    (μ := μ.restrict s) monotone_r7TargetNormalWindowNatSet
  rw [iUnion_r7TargetNormalWindowNatSet] at hlim
  change Tendsto (fun n : ℕ => μ.restrict s (r7TargetNormalWindowNatSet n)) atTop
    (𝓝 (μ.restrict s Set.univ)) at hlim
  have hrewrite : ∀ n : ℕ,
      (r7TargetJointMeasure L beta (Icc (-(n : ℝ)) n)) s =
        (μ.restrict s) (r7TargetNormalWindowNatSet n) := by
    intro n
    rw [r7TargetJointMeasure_normalWindowNat_eq_restrict_univ]
    rw [Measure.restrict_apply (measurableSet_r7TargetNormalWindowNatSet n)]
    rw [Measure.restrict_apply hs]
    rw [inter_comm]
  apply (tendsto_congr' (Filter.Eventually.of_forall hrewrite)).mpr
    (by simpa [μ] using hlim)

end
end VPSP.R7TargetNormalWindowMeasureExhaustion20260923

#print axioms VPSP.R7TargetNormalWindowMeasureExhaustion20260923.r7TargetJointMeasure_normalWindowNat_eq_restrict_univ
#print axioms VPSP.R7TargetNormalWindowMeasureExhaustion20260923.tendsto_r7TargetJointMeasure_normalWindowNat_apply
