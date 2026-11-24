import Research.NoiseSelectedRectification.P2NSRSMovingCentreSourceSliceLayers20260925
import Research.NoiseSelectedRectification.P2FixedPivotNormalGramContinuity

/-!
# Fixed-pivot range projection middleware

On a fixed normal-pivot cell the derivative-image frame and its Gram inverse
are continuous.  This file assembles their explicit Cramer orthogonal
projector, identifies it with Mathlib's subtype-valued
`derivativeRangeProjection`, and proves joint continuity.
-/

namespace VPSP.P2NSRSFixedPivotRangeProjection20260925

open MeasureTheory Set Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2FixedPivotNormalGramContinuity
open VPSP.P2NSRSMovingCentreSourceSliceLayers20260925

noncomputable section

variable {d m : ℕ}

/-- Explicit Gram-inverse projector onto the derivative-image frame on one
fixed pivot cell. -/
def fixedPivotRangeProjectionValue
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) (y : NSRSAmbient m) : NSRSAmbient m :=
  ∑ i : {j : Fin m // j ∈ I},
    (∑ k : {j : Fin m // j ∈ I},
      pivotDerivativeGramInverseEntry f I i k x *
        inner ℝ (pivotDerivativeCoordinate f I k x) y) •
      pivotDerivativeCoordinate f I i x

theorem continuous_pivotDerivativeGramInverseEntry_on_cell
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) (i j : {k : Fin m // k ∈ I}) :
    Continuous (fun x : normalPivotCell f I =>
      pivotDerivativeGramInverseEntry f I i j x) := by
  have hgram := continuous_pivotDerivativeGram f hf I
  have hdet := continuous_pivotDerivativeGram_det f hf I
  have hadj : Continuous (fun x : normalPivotCell f I =>
      (pivotDerivativeGram f I x).adjugate i j) := by
    rw [show (fun x : normalPivotCell f I =>
        (pivotDerivativeGram f I x).adjugate i j) =
      fun x : normalPivotCell f I =>
        ((pivotDerivativeGram f I (x : NSRSAmbient d)).updateRow j
          (Pi.single i 1)).det by
        funext x
        exact Matrix.adjugate_apply (pivotDerivativeGram f I x) i j]
    apply Continuous.matrix_det
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact continuous_const
    · have hab : Continuous (fun x : normalPivotCell f I =>
          pivotDerivativeGram f I x a b) := by
        have heval : Continuous (fun M : Matrix {j : Fin m // j ∈ I}
            {j : Fin m // j ∈ I} ℝ => M a b) :=
          (continuous_apply b).comp (continuous_apply a)
        exact heval.comp hgram
      simpa [Matrix.updateRow_apply, ha] using hab
  have hdet_ne : ∀ x : normalPivotCell f I,
      (pivotDerivativeGram f I x).det ≠ 0 := fun x =>
    (pivotDerivativeGram_det_pos_on_cell f I x x.property).ne'
  apply Continuous.congr (hadj.div hdet hdet_ne)
  intro x
  simp [pivotDerivativeGramInverseEntry, pivotDerivativeGramAdjugateEntry,
    hdet_ne x]

/-- The explicit fixed-pivot projector is jointly continuous in its centre
and output-space argument. -/
theorem continuous_fixedPivotRangeProjectionValue
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) :
    Continuous (fun p : normalPivotCell f I × NSRSAmbient m =>
      fixedPivotRangeProjectionValue f I p.1 p.2) := by
  unfold fixedPivotRangeProjectionValue
  apply continuous_finsetSum
  intro i _
  have hcoeff : Continuous (fun p : normalPivotCell f I × NSRSAmbient m =>
      ∑ k : {j : Fin m // j ∈ I},
        pivotDerivativeGramInverseEntry f I i k p.1 *
          inner ℝ (pivotDerivativeCoordinate f I k p.1) p.2) := by
    apply continuous_finsetSum
    intro k _
    exact ((continuous_pivotDerivativeGramInverseEntry_on_cell f hf I i k).comp
      continuous_fst).mul
        (((continuous_pivotDerivativeCoordinate f hf I k).comp continuous_fst).inner
          continuous_snd)
  have hvec : Continuous (fun p : normalPivotCell f I × NSRSAmbient m =>
      pivotDerivativeCoordinate f I i p.1) :=
    (continuous_pivotDerivativeCoordinate f hf I i).comp continuous_fst
  exact hcoeff.smul hvec

/-- On a live fixed pivot cell, the derivative images of the literal pivot
normal frame span the whole actual derivative range. -/
theorem span_pivotDerivativeCoordinate_eq_fderiv_range
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) :
    Submodule.span ℝ (Set.range (fun i : {j : Fin m // j ∈ I} =>
      pivotDerivativeCoordinate f I i x)) =
        (fderiv ℝ f x).toLinearMap.range := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨pivotNormalFrame f I x i, rfl⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨k, hk, n, hn, hv⟩ :=
      Submodule.exists_add_mem_mem_orthogonal
        (K := (fderiv ℝ f x).toLinearMap.ker) v
    have hnspan : n ∈ Submodule.span ℝ
        (Set.range (pivotNormalFrame f I x)) := by
      rw [span_pivotNormalFrame_eq_submersionNormalSpace_on_cell f I x x.property]
      exact hn
    have hnormalImage : (fderiv ℝ f x) n ∈ Submodule.span ℝ
        (Set.range (fun i : {j : Fin m // j ∈ I} =>
          pivotDerivativeCoordinate f I i x)) := by
      refine Submodule.span_induction (p := fun u _ =>
      (fderiv ℝ f x) u ∈ Submodule.span ℝ
        (Set.range (fun i : {j : Fin m // j ∈ I} =>
          pivotDerivativeCoordinate f I i x))) ?_ ?_ ?_ ?_ hnspan
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, by
          simp [pivotDerivativeCoordinate]⟩
      · simp
      · intro u w _ _ hu hw
        simpa using add_mem hu hw
      · intro c u _ hu
        simpa using Submodule.smul_mem _ c hu
    have hk0 : (fderiv ℝ f x) k = 0 := by
      exact hk
    simpa [hv, map_add, hk0] using hnormalImage

/-- The explicit Cramer formula has the same inner products against every
fixed derivative-image frame vector as the original ambient vector. -/
theorem inner_fixedPivotRangeProjectionValue_coordinate
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) (y : NSRSAmbient m)
    (j : {k : Fin m // k ∈ I}) :
    inner ℝ (fixedPivotRangeProjectionValue f I x y)
        (pivotDerivativeCoordinate f I j x) =
      inner ℝ y (pivotDerivativeCoordinate f I j x) := by
  let b : {k : Fin m // k ∈ I} → ℝ :=
    fun k => inner ℝ (pivotDerivativeCoordinate f I k x) y
  have hformula :
      inner ℝ (fixedPivotRangeProjectionValue f I x y)
          (pivotDerivativeCoordinate f I j x) =
        Matrix.mulVec (pivotDerivativeGram f I x)
          (Matrix.mulVec (pivotDerivativeGramInverse f I x) b) j := by
    rw [real_inner_comm]
    simp [fixedPivotRangeProjectionValue, inner_sum, inner_smul_right,
      Matrix.mulVec, dotProduct, b,
      pivotDerivativeGramInverse, pivotDerivativeGram,
      pivotDerivativeGramEntry, real_inner_comm, mul_comm]
  rw [hformula]
  rw [Matrix.mulVec_mulVec,
    pivotDerivativeGram_mul_inverse_on_cell f I x x.property]
  simp [b, real_inner_comm]

/-- The explicit fixed-pivot Cramer projector is exactly Mathlib's
orthogonal projection onto the literal range of `Df(x)`.  This is pointwise
linear algebra on the existing cell and introduces no chart or radius. -/
theorem fixedPivotRangeProjectionValue_eq_derivativeRangeProjection
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) (y : NSRSAmbient m) :
    fixedPivotRangeProjectionValue f I x y =
      (derivativeRangeProjection (fderiv ℝ f x) y : NSRSAmbient m) := by
  let K := (fderiv ℝ f x).toLinearMap.range
  let p := fixedPivotRangeProjectionValue f I x y
  have hp : p ∈ K := by
    change fixedPivotRangeProjectionValue f I x y ∈
      (fderiv ℝ f x).toLinearMap.range
    rw [← span_pivotDerivativeCoordinate_eq_fderiv_range f I x]
    unfold fixedPivotRangeProjectionValue
    exact sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)
  have horth : ∀ w ∈ K, inner ℝ (y - p) w = 0 := by
    intro w hw
    change w ∈ (fderiv ℝ f x).toLinearMap.range at hw
    rw [← span_pivotDerivativeCoordinate_eq_fderiv_range f I x] at hw
    refine Submodule.span_induction (p := fun w _ => inner ℝ (y - p) w = 0)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      rw [inner_sub_left,
        inner_fixedPivotRangeProjectionValue_coordinate f I x y j]
      simp
    · simp
    · intro u v _ _ hu hv
      simp [inner_add_right, hu, hv]
    · intro c u _ hu
      simp [inner_smul_right, hu]
  change p = K.starProjection y
  exact (K.eq_starProjection_of_mem_of_inner_eq_zero hp horth).symm

/-- Compatibility alias retained for downstream code that packages the
pointwise identity as one proposition. -/
def HasFixedPivotRangeProjectionIdentification
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m)) : Prop :=
  ∀ (x : normalPivotCell f I) (y : NSRSAmbient m),
    fixedPivotRangeProjectionValue f I x y =
      (derivativeRangeProjection (fderiv ℝ f x) y : NSRSAmbient m)

theorem hasFixedPivotRangeProjectionIdentification
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m)) :
    HasFixedPivotRangeProjectionIdentification f I :=
  fixedPivotRangeProjectionValue_eq_derivativeRangeProjection f I

/-- The explicit identification upgrades the current fixed-pivot continuity
APIs to joint continuity of the genuine frozen range projection. -/
theorem continuous_fixedPivot_frozenRangeProjectionValue
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) :
    Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      (derivativeRangeProjection (fderiv ℝ f p.1) (f p.2) : NSRSAmbient m)) := by
  have h := (continuous_fixedPivotRangeProjectionValue f hf I).comp
    (continuous_fst.prodMk (hf.continuous.comp continuous_snd))
  apply h.congr
  intro p
  exact fixedPivotRangeProjectionValue_eq_derivativeRangeProjection f I p.1 (f p.2)

/-- The corresponding fixed-grid projected-compatibility layer on the
strongest existing fixed-pivot centre piece is Borel. -/
theorem measurableSet_fixedPivotProjectedCompatibilityLayer
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) (n : ℕ) :
    MeasurableSet {x : normalPivotCell f I |
      ∀ z ∈ Metric.ball (x : NSRSAmbient d) (1 / ((n : ℝ) + 1)),
        (derivativeRangeProjection (fderiv ℝ f x) (f z) : NSRSAmbient m) =
            (derivativeRangeProjection (fderiv ℝ f x) (f x) : NSRSAmbient m) →
          f z = f x} := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hfailure :=
    measurableSet_exists_mem_ball_projected_eq_value_ne_of_jointContinuous
      (X := normalPivotCell f I) (E := NSRSAmbient d)
      (F := NSRSAmbient m) (G := NSRSAmbient m)
      (0 : NSRSAmbient d)
      (fun x : normalPivotCell f I => (x : NSRSAmbient d)) continuous_subtype_val
      (fun p : normalPivotCell f I × NSRSAmbient d =>
        (derivativeRangeProjection (fderiv ℝ f p.1) (f p.2) : NSRSAmbient m))
      (continuous_fixedPivot_frozenRangeProjectionValue f hf I)
      f hf.continuous r
  have heq : {x : normalPivotCell f I |
      ∀ z ∈ Metric.ball (x : NSRSAmbient d) r,
        (derivativeRangeProjection (fderiv ℝ f x) (f z) : NSRSAmbient m) =
            (derivativeRangeProjection (fderiv ℝ f x) (f x) : NSRSAmbient m) →
          f z = f x} =
      {x : normalPivotCell f I | ∃ z : NSRSAmbient d,
        dist z (x : NSRSAmbient d) < r ∧
        (derivativeRangeProjection (fderiv ℝ f x) (f z) : NSRSAmbient m) =
          (derivativeRangeProjection (fderiv ℝ f x) (f x) : NSRSAmbient m) ∧
        f z ≠ f x}ᶜ := by
    ext x
    constructor
    · intro h hbad
      rcases hbad with ⟨z, hz, hp, hfne⟩
      exact hfne (h z hz hp)
    · intro h z hz hp
      by_contra hfne
      exact h ⟨z, hz, hp, hfne⟩
  rw [heq]
  exact hfailure.compl

end
end VPSP.P2NSRSFixedPivotRangeProjection20260925

#print axioms VPSP.P2NSRSFixedPivotRangeProjection20260925.continuous_pivotDerivativeGramInverseEntry_on_cell
#print axioms VPSP.P2NSRSFixedPivotRangeProjection20260925.continuous_fixedPivotRangeProjectionValue
#print axioms VPSP.P2NSRSFixedPivotRangeProjection20260925.fixedPivotRangeProjectionValue_eq_derivativeRangeProjection
#print axioms VPSP.P2NSRSFixedPivotRangeProjection20260925.continuous_fixedPivot_frozenRangeProjectionValue
#print axioms VPSP.P2NSRSFixedPivotRangeProjection20260925.measurableSet_fixedPivotProjectedCompatibilityLayer
