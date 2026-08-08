import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Jacobian
import Research.NoiseSelectedRectification.P1TwoVariableTubeJacobian
import Research.NoiseSelectedRectification.P1GaussianNormalProfile
import Research.NoiseSelectedRectification.P1TwoNormalGaussianMass

/-!
# A genuine mixed-codimension nonlinear witness

The general P1 theorem cannot be advertised as a mixed-codimension theorem
until one can place its hypotheses on an actual nonlinear forward map, rather
than on an abstract list of weights.  This file supplies the smallest useful
test case.  The polynomial map

`F(x,y) = (x*y, y*(y-1))`

has the zero fibre

`{(s,0) : s ∈ R} ∪ {(0,1)}`.

The first component is a noncompact clean codimension-one stratum and the
second is an isolated clean codimension-two stratum.  Both normal forms and
their actual Frechet derivatives are proved below.  This is deliberately a
geometry witness only: it does *not* yet assert a small-noise posterior
asymptotic or a nonlinear coarea theorem.
-/

namespace VPSP.P1MixedCodimensionPolynomialWitness

open Filter Topology
open MeasureTheory Set
open VPSP.P1GaussianNormalProfile
open VPSP.P1TwoNormalGaussianMass

noncomputable section

/-- A polynomial forward map with one noncompact sheet and one isolated
zero-fibre component. -/
def mixedForward (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * z.2, z.2 * (z.2 - 1))

/-- The noncompact codimension-one component of the zero fibre. -/
def sheetPoint (s : ℝ) : ℝ × ℝ := (s, 0)

/-- The isolated codimension-two component of the zero fibre. -/
def isolatedPoint : ℝ × ℝ := (0, 1)

theorem mixedForward_sheetPoint (s : ℝ) : mixedForward (sheetPoint s) = (0, 0) := by
  simp [mixedForward, sheetPoint]

theorem mixedForward_isolatedPoint : mixedForward isolatedPoint = (0, 0) := by
  simp [mixedForward, isolatedPoint]

/-- The zero fibre is *exactly* the advertised noncompact sheet together
with a spatially separate isolated point. -/
theorem mixedForward_eq_zero_iff (z : ℝ × ℝ) :
    mixedForward z = (0, 0) ↔ z.2 = 0 ∨ (z.1 = 0 ∧ z.2 = 1) := by
  constructor
  · intro hz
    have hfirst : z.1 * z.2 = 0 := by
      simpa [mixedForward] using congrArg Prod.fst hz
    have hsecond : z.2 * (z.2 - 1) = 0 := by
      simpa [mixedForward] using congrArg Prod.snd hz
    rcases mul_eq_zero.mp hsecond with hy | hy
    · exact Or.inl hy
    · right
      have hyone : z.2 = 1 := sub_eq_zero.mp hy
      constructor
      · rcases mul_eq_zero.mp hfirst with hx | hz0
        · exact hx
        · linarith
      · exact hyone
  · rintro (hy | ⟨hx, hy⟩)
    · simp [mixedForward, hy]
    · simp [mixedForward, hx, hy]

/-- The actual derivative of the polynomial forward map. -/
def mixedForwardDerivative (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![z.2, z.1; 0, 2 * z.2 - 1]).toContinuousLinearMap

theorem hasFDerivAt_mixedForward (z : ℝ × ℝ) :
    HasFDerivAt mixedForward (mixedForwardDerivative z) z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hfirst := hfst.mul hsnd
  have hsecond := hsnd.mul (hsnd.sub_const 1)
  unfold mixedForward mixedForwardDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfirst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp <;> ring

/-- On the sheet, the derivative has one active normal direction.  The
displayed factorization is stronger than merely writing a matrix determinant:
it identifies the tangent kernel and the normal image explicitly. -/
theorem mixedForwardDerivative_on_sheet (s : ℝ) (w : ℝ × ℝ) :
    mixedForwardDerivative (sheetPoint s) w = w.2 • (s, -1) := by
  unfold mixedForwardDerivative sheetPoint
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  apply Prod.ext
  · simp [smul_eq_mul]
    ring
  · simp [smul_eq_mul]

theorem mixedForwardDerivative_sheet_tangent_zero (s : ℝ) :
    mixedForwardDerivative (sheetPoint s) (1, 0) = (0, 0) := by
  rw [mixedForwardDerivative_on_sheet]
  change (0 : ℝ) • (s, -1) = (0, 0)
  apply Prod.ext <;> simp

theorem mixedForwardDerivative_sheet_normal_nonzero (s : ℝ) :
    mixedForwardDerivative (sheetPoint s) (0, 1) ≠ (0, 0) := by
  rw [mixedForwardDerivative_on_sheet]
  simp

/-- The squared Euclidean Gram factor of the sheet's active normal column.
It is bounded away from zero on the whole noncompact sheet. -/
def sheetNormalGram (s : ℝ) : ℝ := s ^ 2 + 1

theorem sheetNormalGram_eq_column_square_sum (s : ℝ) :
    sheetNormalGram s = s ^ 2 + (-1 : ℝ) ^ 2 := by
  simp [sheetNormalGram]

theorem sheetNormalGram_pos (s : ℝ) : 0 < sheetNormalGram s := by
  dsimp [sheetNormalGram]
  positivity

theorem sheetNormalGram_ge_one (s : ℝ) : 1 ≤ sheetNormalGram s := by
  dsimp [sheetNormalGram]
  nlinarith [sq_nonneg s]

/-- Exact tangent--normal expansion on the noncompact sheet.  The term
`(0,h^2)` is a genuine quadratic remainder, not a supplied error bound. -/
theorem mixedForward_sheet_normal_form (s h : ℝ) :
    mixedForward (s, h) = h • (s, -1) + (0, h ^ 2) := by
  apply Prod.ext <;> simp [mixedForward, smul_eq_mul] <;> ring

/-- Squared Euclidean residual energy, written explicitly on product
coordinates so the theorem does not accidentally use the product max norm. -/
def mixedEnergy (z : ℝ × ℝ) : ℝ :=
  (mixedForward z).1 ^ 2 + (mixedForward z).2 ^ 2

/-- Exact residual energy in a normal coordinate of the noncompact sheet. -/
theorem mixedEnergy_on_sheet (s h : ℝ) :
    mixedEnergy (s, h) = h ^ 2 * (s ^ 2 + (h - 1) ^ 2) := by
  simp only [mixedEnergy, mixedForward]
  ring

/-- The sheet energy has a true local lower normal bound.  In particular the
normal scale does not degenerate anywhere along the noncompact stratum. -/
theorem sheet_energy_lower_bound
    {s h : ℝ} (hh : |h| ≤ 1 / 2) :
    h ^ 2 * (s ^ 2 + 1 / 4) ≤ mixedEnergy (s, h) := by
  rw [mixedEnergy_on_sheet]
  have hinterval : -(1 / 2 : ℝ) ≤ h ∧ h ≤ 1 / 2 := abs_le.mp hh
  have hsq : 1 / 4 ≤ (h - 1) ^ 2 := by
    nlinarith [sq_nonneg (h + 1 / 2)]
  have hfactor : s ^ 2 + 1 / 4 ≤ s ^ 2 + (h - 1) ^ 2 := by linarith
  exact mul_le_mul_of_nonneg_left hfactor (sq_nonneg h)

/-- The corresponding local upper normal bound keeps the nonlinear sheet
remainder quantitatively visible. -/
theorem sheet_energy_upper_bound
    {s h : ℝ} (hh : |h| ≤ 1 / 2) :
    mixedEnergy (s, h) ≤ h ^ 2 * (s ^ 2 + 9 / 4) := by
  rw [mixedEnergy_on_sheet]
  have hinterval : -(1 / 2 : ℝ) ≤ h ∧ h ≤ 1 / 2 := abs_le.mp hh
  have hsq : (h - 1) ^ 2 ≤ 9 / 4 := by
    nlinarith [sq_nonneg (h + 1 / 2)]
  have hfactor : s ^ 2 + (h - 1) ^ 2 ≤ s ^ 2 + 9 / 4 := by linarith
  exact mul_le_mul_of_nonneg_left hfactor (sq_nonneg h)

/-- A chart centred at the isolated component. -/
def isolatedTubeCoordinate (z : ℝ × ℝ) : ℝ × ℝ := (z.1, 1 + z.2)

/-- The exact ambient derivative of the isolated-branch translation chart. -/
def isolatedTubeCoordinateDerivative : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![1, 0; 0, 1]).toContinuousLinearMap

theorem hasFDerivAt_isolatedTubeCoordinate (z : ℝ × ℝ) :
    HasFDerivAt isolatedTubeCoordinate isolatedTubeCoordinateDerivative z := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hsecond : HasFDerivAt (fun w : ℝ × ℝ => 1 + w.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    simpa using hsnd.const_add 1
  unfold isolatedTubeCoordinate isolatedTubeCoordinateDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk hfst hsecond using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Prod.ext <;> simp

theorem isolatedTubeCoordinateDerivative_det : isolatedTubeCoordinateDerivative.det = 1 := by
  unfold isolatedTubeCoordinateDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

theorem isolatedTubeCoordinate_bijective : Function.Bijective isolatedTubeCoordinate := by
  constructor
  · intro a b hab
    have hfirst : a.1 = b.1 := by
      simpa [isolatedTubeCoordinate] using congrArg Prod.fst hab
    have hsecond : 1 + a.2 = 1 + b.2 := by
      simpa [isolatedTubeCoordinate] using congrArg Prod.snd hab
    exact Prod.ext hfirst (by linarith)
  · intro z
    refine ⟨(z.1, z.2 - 1), ?_⟩
    ext <;> simp [isolatedTubeCoordinate]

/-- At the isolated point the derivative is the identity; this is the actual
codimension-two clean branch, not a formal multiplicity coefficient. -/
theorem mixedForwardDerivative_at_isolatedPoint (w : ℝ × ℝ) :
    mixedForwardDerivative isolatedPoint w = w := by
  unfold mixedForwardDerivative isolatedPoint
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  apply Prod.ext
  · simp
  · simp
    ring

theorem mixedForwardDerivative_det_at_isolatedPoint :
    (mixedForwardDerivative isolatedPoint).det = 1 := by
  unfold mixedForwardDerivative isolatedPoint
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

/-- Exact quadratic normal form near the isolated component. -/
theorem mixedForward_isolated_normal_form (u v : ℝ) :
    mixedForward (isolatedTubeCoordinate (u, v)) = (u, v) + (u * v, v ^ 2) := by
  apply Prod.ext <;> simp [mixedForward, isolatedTubeCoordinate] <;> ring

/-- Exact residual energy in the two normal coordinates of the isolated
component. -/
theorem mixedEnergy_at_isolated (u v : ℝ) :
    mixedEnergy (isolatedTubeCoordinate (u, v)) =
      (1 + v) ^ 2 * (u ^ 2 + v ^ 2) := by
  simp only [mixedEnergy, mixedForward, isolatedTubeCoordinate]
  ring

/-- A genuine codimension-two local lower bound at the isolated component. -/
theorem isolated_energy_lower_bound
    {u v : ℝ} (hv : |v| ≤ 1 / 2) :
    (1 / 4 : ℝ) * (u ^ 2 + v ^ 2) ≤ mixedEnergy (isolatedTubeCoordinate (u, v)) := by
  rw [mixedEnergy_at_isolated]
  have hinterval : -(1 / 2 : ℝ) ≤ v ∧ v ≤ 1 / 2 := abs_le.mp hv
  have hscale : (1 / 4 : ℝ) ≤ (1 + v) ^ 2 := by
    nlinarith [sq_nonneg (v - 1 / 2)]
  have hnonneg : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right hscale hnonneg

/-- The isolated local energy also has a finite upper normal bound on the
same tube, so the codimension-two Gaussian comparison is two-sided. -/
theorem isolated_energy_upper_bound
    {u v : ℝ} (hv : |v| ≤ 1 / 2) :
    mixedEnergy (isolatedTubeCoordinate (u, v)) ≤
      (9 / 4 : ℝ) * (u ^ 2 + v ^ 2) := by
  rw [mixedEnergy_at_isolated]
  have hinterval : -(1 / 2 : ℝ) ≤ v ∧ v ≤ 1 / 2 := abs_le.mp hv
  have hscale : (1 + v) ^ 2 ≤ (9 / 4 : ℝ) := by
    nlinarith [sq_nonneg (v + 1 / 2)]
  have hnonneg : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right hscale hnonneg

/-- The two literal half-width tubes used by the mixed-codimension witness. -/
def sheetHalfTube : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)

def isolatedHalfTube : Set (ℝ × ℝ) :=
  Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- The full translated normal tube at the isolated branch.  Its first
coordinate is itself normal, so it is not artificially compactified. -/
def isolatedNormalTube : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- The translation chart identifies the isolated normal tube with its
literal ambient vertical strip.  Recording this equality prevents the
posterior reassembly below from treating a coordinate image as a new branch
measure. -/
theorem isolatedTubeCoordinate_image_isolatedNormalTube :
    isolatedTubeCoordinate '' isolatedNormalTube =
      Set.univ ×ˢ Icc (1 / 2 : ℝ) (3 / 2) := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases hu with ⟨-, huv⟩
    constructor
    · exact Set.mem_univ _
    · change 1 / 2 ≤ 1 + u.2 ∧ 1 + u.2 ≤ 3 / 2
      constructor <;> linarith [huv.1, huv.2]
  · intro hz
    rcases hz with ⟨-, hy⟩
    refine ⟨(z.1, z.2 - 1), ?_, ?_⟩
    · constructor
      · exact Set.mem_univ _
      · change -(1 / 2 : ℝ) ≤ z.2 - 1 ∧ z.2 - 1 ≤ 1 / 2
        constructor <;> linarith [hy.1, hy.2]
    · ext <;> simp [isolatedTubeCoordinate]

theorem measurableSet_isolatedTubeCoordinate_image_isolatedNormalTube :
    MeasurableSet (isolatedTubeCoordinate '' isolatedNormalTube) := by
  rw [isolatedTubeCoordinate_image_isolatedNormalTube]
  exact MeasurableSet.univ.prod measurableSet_Icc

/-- The literal complement of the two vertically adjacent normal windows.
It is kept as a physical ambient set, rather than an abstract `complement`
field, so its energy barrier can be checked directly on the polynomial map. -/
def outsideNormalWindows : Set (ℝ × ℝ) :=
  {z | z.2 ≤ -(1 / 2 : ℝ) ∨ (3 / 2 : ℝ) ≤ z.2}

theorem measurableSet_outsideNormalWindows : MeasurableSet outsideNormalWindows := by
  exact ((continuous_snd.measurable measurableSet_Iic).union
    (continuous_snd.measurable measurableSet_Ici))

/-- Any point outside the sheet normal tube is accounted for either by the
isolated branch tube or by the literal ambient outside region.  This is the
set-theoretic part of the actual branch reassembly. -/
theorem sheetHalfTube_compl_subset_isolatedTube_or_outsideNormalWindows :
    sheetHalfTubeᶜ ⊆
      (isolatedTubeCoordinate '' isolatedNormalTube) ∪ outsideNormalWindows := by
  intro z hz
  have hnot_sheet : ¬ (-(1 / 2 : ℝ) ≤ z.2 ∧ z.2 ≤ 1 / 2) := by
    intro hy
    apply hz
    exact ⟨Set.mem_univ _, hy⟩
  by_cases hlow : z.2 ≤ -(1 / 2 : ℝ)
  · right
    simpa [outsideNormalWindows] using (Or.inl hlow :
      z.2 ≤ -(1 / 2 : ℝ) ∨ (3 / 2 : ℝ) ≤ z.2)
  have hsheet_lower : -(1 / 2 : ℝ) ≤ z.2 := le_of_not_ge hlow
  have hsheet_upper : (1 / 2 : ℝ) < z.2 := by
    apply lt_of_not_ge
    intro h
    exact hnot_sheet ⟨hsheet_lower, h⟩
  by_cases hupper : z.2 ≤ 3 / 2
  · left
    rw [isolatedTubeCoordinate_image_isolatedNormalTube]
    exact ⟨Set.mem_univ _, hsheet_upper.le, hupper⟩
  · right
    simpa [outsideNormalWindows] using (Or.inr (le_of_not_ge hupper) :
      z.2 ≤ -(1 / 2 : ℝ) ∨ (3 / 2 : ℝ) ≤ z.2)

/-- Outside both normal windows, the actual nonlinear residual has a fixed
energy gap.  This is the concrete near-level-set ingredient that an abstract
variable-rank theorem must obtain from its geometric hypotheses. -/
theorem mixedEnergy_ge_nine_sixteenths_of_outside_normal_windows
    (z : ℝ × ℝ) (hy : z.2 ≤ -(1 / 2 : ℝ) ∨ (3 / 2 : ℝ) ≤ z.2) :
    (9 / 16 : ℝ) ≤ mixedEnergy z := by
  have hproduct : (3 / 4 : ℝ) ≤ z.2 * (z.2 - 1) := by
    rcases hy with hlow | hhigh
    · have hnonneg : 0 ≤ (z.2 + 1 / 2) * (z.2 - 3 / 2) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      nlinarith
    · have hnonneg : 0 ≤ (z.2 + 1 / 2) * (z.2 - 3 / 2) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  have hproduct_nonneg : 0 ≤ z.2 * (z.2 - 1) := by linarith
  have hsquare : (3 / 4 : ℝ) ^ 2 ≤ (z.2 * (z.2 - 1)) ^ 2 :=
    (sq_le_sq₀ (by norm_num) hproduct_nonneg).mpr hproduct
  unfold mixedEnergy mixedForward
  nlinarith [sq_nonneg (z.1 * z.2)]

/-- The physical outside region has the certified residual-energy barrier. -/
theorem mixedEnergy_ge_nine_sixteenths_on_outsideNormalWindows
    {z : ℝ × ℝ} (hz : z ∈ outsideNormalWindows) :
    (9 / 16 : ℝ) ≤ mixedEnergy z := by
  simpa [outsideNormalWindows] using
    mixedEnergy_ge_nine_sixteenths_of_outside_normal_windows z hz

/-- A genuine near-level cover for this one nonlinear map.  Every point with
energy at most `1/16` is in the noncompact sheet tube or in the translated
isolated normal tube.  No abstract cover multiplicity is supplied. -/
theorem lowEnergy_mem_sheetHalfTube_or_isolatedNormalTubeImage
    (z : ℝ × ℝ) (hz : mixedEnergy z ≤ (1 / 16 : ℝ)) :
    z ∈ sheetHalfTube ∨ z ∈ isolatedTubeCoordinate '' isolatedNormalTube := by
  by_cases hsheet : z ∈ sheetHalfTube
  · exact Or.inl hsheet
  · right
    have hyoutside : z.2 < -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) < z.2 := by
      have hnotinterval : ¬ (-(1 / 2 : ℝ) ≤ z.2 ∧ z.2 ≤ 1 / 2) := by
        intro hy
        apply hsheet
        exact ⟨Set.mem_univ _, hy⟩
      rcases not_and_or.mp hnotinterval with hlow | hhigh
      · exact Or.inl (lt_of_not_ge hlow)
      · exact Or.inr (lt_of_not_ge hhigh)
    have hnotlow : ¬ z.2 ≤ -(1 / 2 : ℝ) := by
      intro hlow
      have hgap := mixedEnergy_ge_nine_sixteenths_of_outside_normal_windows z (Or.inl hlow)
      linarith
    have hupper : z.2 ≤ 3 / 2 := by
      by_contra hnot
      have hhigh : (3 / 2 : ℝ) ≤ z.2 := le_of_not_ge hnot
      have hgap := mixedEnergy_ge_nine_sixteenths_of_outside_normal_windows z (Or.inr hhigh)
      linarith
    have hsheetupper : (1 / 2 : ℝ) < z.2 := by
      rcases hyoutside with hlow | hhigh
      · exact False.elim (hnotlow hlow.le)
      · exact hhigh
    refine ⟨(z.1, z.2 - 1), ?_, ?_⟩
    · constructor
      · exact Set.mem_univ _
      · exact ⟨by linarith, by linarith⟩
    · ext <;> simp [isolatedTubeCoordinate]

/-- The literal scalar Gaussian likelihood for this actual polynomial
residual energy.  It is introduced separately from the generic normal-mass
lemmas because `ℝ × ℝ` carries a product max norm in Lean, whereas the
geometric residual energy here is the explicit Euclidean square sum. -/
def sheetLikelihood (epsilon s h : ℝ) : ℝ :=
  Real.exp (-(mixedEnergy (s, h)) / (2 * epsilon ^ 2))

def isolatedLikelihood (epsilon : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(mixedEnergy (isolatedTubeCoordinate z)) / (2 * epsilon ^ 2))

/-- The ambient likelihood is intentionally stated before it is pulled into
either local chart.  This prevents a coordinate Gaussian profile from being
mistaken for a separate posterior density. -/
def ambientLikelihood (epsilon : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.exp (-(mixedEnergy x) / (2 * epsilon ^ 2))

/-- The exact fixed residual barrier gives a genuine Gaussian suppression of
the ambient outside region.  This is a pointwise statement about the
polynomial likelihood, not a prescribed complement budget. -/
theorem ambientLikelihood_le_outsideNormalWindows_tail
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {x : ℝ × ℝ}
    (hx : x ∈ outsideNormalWindows) :
    ambientLikelihood epsilon x ≤
      Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) := by
  unfold ambientLikelihood
  apply Real.exp_le_exp.mpr
  have henergy : (9 / 16 : ℝ) ≤ mixedEnergy x :=
    mixedEnergy_ge_nine_sixteenths_on_outsideNormalWindows hx
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hquotient :
      (9 / 16 : ℝ) / (2 * epsilon ^ 2) ≤
        mixedEnergy x / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right henergy hden.le
  calc
    -(mixedEnergy x) / (2 * epsilon ^ 2) =
        -(mixedEnergy x / (2 * epsilon ^ 2)) := by ring
    _ ≤ -((9 / 16 : ℝ) / (2 * epsilon ^ 2)) := neg_le_neg hquotient
    _ = -(9 / 32 : ℝ) / epsilon ^ 2 := by ring

/-- The unnormalized standard Gaussian prior.  Keeping it separate from the
likelihood makes the witness a genuine Gaussian inverse problem, rather than
an infinite-volume tube calculation along the noncompact sheet. -/
def gaussianPrior (x : ℝ × ℝ) : ℝ :=
  Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2)

/-- The actual unnormalized posterior density for the polynomial witness. -/
def mixedPosteriorDensity (epsilon : ℝ) (x : ℝ × ℝ) : ℝ :=
  gaussianPrior x * ambientLikelihood epsilon x

theorem mixedEnergy_nonneg (x : ℝ × ℝ) : 0 ≤ mixedEnergy x := by
  unfold mixedEnergy
  positivity

theorem ambientLikelihood_nonneg (epsilon : ℝ) (x : ℝ × ℝ) :
    0 ≤ ambientLikelihood epsilon x := Real.exp_nonneg _

theorem ambientLikelihood_le_one (epsilon : ℝ) (x : ℝ × ℝ) :
    ambientLikelihood epsilon x ≤ 1 := by
  unfold ambientLikelihood
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mixedEnergy_nonneg x)) (by positivity)

theorem gaussianPrior_nonneg (x : ℝ × ℝ) : 0 ≤ gaussianPrior x := Real.exp_nonneg _

theorem gaussianPrior_le_one (x : ℝ × ℝ) : gaussianPrior x ≤ 1 := by
  unfold gaussianPrior
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (by norm_num)

theorem gaussianPrior_eq_product (x : ℝ × ℝ) :
    gaussianPrior x =
      Real.exp (-(1 / 2 : ℝ) * x.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * x.2 ^ 2) := by
  unfold gaussianPrior
  rw [← Real.exp_add]
  congr 1
  ring

theorem integrable_gaussianPrior : Integrable gaussianPrior volume := by
  have hfactor : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hproduct : Integrable (fun x : ℝ × ℝ =>
      Real.exp (-(1 / 2 : ℝ) * x.1 ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * x.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact hfactor.mul_prod hfactor
  refine hproduct.congr ?_
  filter_upwards with x
  exact (gaussianPrior_eq_product x).symm

theorem mixedPosteriorDensity_nonneg (epsilon : ℝ) (x : ℝ × ℝ) :
    0 ≤ mixedPosteriorDensity epsilon x :=
  mul_nonneg (gaussianPrior_nonneg x) (ambientLikelihood_nonneg epsilon x)

theorem mixedPosteriorDensity_pos (epsilon : ℝ) (x : ℝ × ℝ) :
    0 < mixedPosteriorDensity epsilon x := by
  unfold mixedPosteriorDensity gaussianPrior ambientLikelihood
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem mixedPosteriorDensity_le_gaussianPrior (epsilon : ℝ) (x : ℝ × ℝ) :
    mixedPosteriorDensity epsilon x ≤ gaussianPrior x := by
  unfold mixedPosteriorDensity
  exact mul_le_of_le_one_right (gaussianPrior_nonneg x)
    (ambientLikelihood_le_one epsilon x)

theorem mixedPosteriorDensity_le_ambientLikelihood (epsilon : ℝ) (x : ℝ × ℝ) :
    mixedPosteriorDensity epsilon x ≤ ambientLikelihood epsilon x := by
  unfold mixedPosteriorDensity
  simpa [mul_comm] using
    (mul_le_of_le_one_right (ambientLikelihood_nonneg epsilon x) (gaussianPrior_le_one x))

theorem continuous_mixedPosteriorDensity (epsilon : ℝ) :
    Continuous (mixedPosteriorDensity epsilon) := by
  unfold mixedPosteriorDensity gaussianPrior ambientLikelihood mixedEnergy mixedForward
  fun_prop

/-- The nonlinear Gaussian posterior is genuinely integrable before any
small-noise comparison or normalization. -/
theorem integrable_mixedPosteriorDensity (epsilon : ℝ) :
    Integrable (mixedPosteriorDensity epsilon) volume := by
  refine integrable_gaussianPrior.mono'
    (continuous_mixedPosteriorDensity epsilon).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mixedPosteriorDensity_nonneg epsilon x)]
  exact mixedPosteriorDensity_le_gaussianPrior epsilon x

/-- The literal physical outside region has an unnormalized posterior bound
obtained from the real Gaussian prior and the certified energy gap. -/
theorem mixedPosteriorDensity_outsideNormalWindows_mass_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ x in outsideNormalWindows, mixedPosteriorDensity epsilon x ∂volume ≤
      Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) *
        ∫ x : ℝ × ℝ, gaussianPrior x ∂volume := by
  let tail : ℝ := Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2)
  have hdensity : IntegrableOn (mixedPosteriorDensity epsilon)
      outsideNormalWindows volume :=
    (integrable_mixedPosteriorDensity epsilon).integrableOn
  have hmajorant : IntegrableOn (fun x : ℝ × ℝ => tail * gaussianPrior x)
      outsideNormalWindows volume :=
    (integrable_gaussianPrior.const_mul tail).integrableOn
  have hpointwise : ∀ x ∈ outsideNormalWindows,
      mixedPosteriorDensity epsilon x ≤ tail * gaussianPrior x := by
    intro x hx
    unfold mixedPosteriorDensity
    calc
      gaussianPrior x * ambientLikelihood epsilon x ≤ gaussianPrior x * tail := by
        apply mul_le_mul_of_nonneg_left
          (ambientLikelihood_le_outsideNormalWindows_tail hepsilon hx)
          (gaussianPrior_nonneg x)
      _ = tail * gaussianPrior x := by ring
  calc
    ∫ x in outsideNormalWindows, mixedPosteriorDensity epsilon x ∂volume ≤
        ∫ x in outsideNormalWindows, tail * gaussianPrior x ∂volume :=
      setIntegral_mono_on hdensity hmajorant measurableSet_outsideNormalWindows hpointwise
    _ = tail * (∫ x in outsideNormalWindows, gaussianPrior x ∂volume) := by
      rw [integral_const_mul]
    _ ≤ tail * (∫ x : ℝ × ℝ, gaussianPrior x ∂volume) := by
      apply mul_le_mul_of_nonneg_left
      · apply setIntegral_le_integral integrable_gaussianPrior
        exact ae_of_all volume fun x => gaussianPrior_nonneg x
      · exact Real.exp_nonneg _
    _ = Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) *
          ∫ x : ℝ × ℝ, gaussianPrior x ∂volume := by rfl

/-- The literal finite normalizing evidence of the mixed-codimension
Gaussian inverse problem. -/
def mixedEvidence (epsilon : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, mixedPosteriorDensity epsilon x ∂volume

theorem mixedEvidence_pos (epsilon : ℝ) : 0 < mixedEvidence epsilon := by
  unfold mixedEvidence
  exact integral_pos_of_integrable_nonneg_nonzero
    (continuous_mixedPosteriorDensity epsilon)
    (integrable_mixedPosteriorDensity epsilon)
    (fun x => mixedPosteriorDensity_nonneg epsilon x)
    (mixedPosteriorDensity_pos epsilon (0, 0)).ne'

/-- The normalized density is defined only after the positive evidence has
been established, so later posterior-law work cannot divide by a formal or
potentially vanishing denominator. -/
def mixedPosteriorWeight (epsilon : ℝ) (x : ℝ × ℝ) : ℝ :=
  mixedPosteriorDensity epsilon x / mixedEvidence epsilon

theorem mixedPosteriorWeight_nonneg (epsilon : ℝ) (x : ℝ × ℝ) :
    0 ≤ mixedPosteriorWeight epsilon x :=
  div_nonneg (mixedPosteriorDensity_nonneg epsilon x) (mixedEvidence_pos epsilon).le

/-- Integrability of the already-normalized density; this is needed before
splitting the ambient posterior across literal physical regions. -/
theorem integrable_mixedPosteriorWeight (epsilon : ℝ) :
    Integrable (mixedPosteriorWeight epsilon) volume := by
  unfold mixedPosteriorWeight
  exact (integrable_mixedPosteriorDensity epsilon).div_const _

theorem integral_mixedPosteriorWeight_eq_one (epsilon : ℝ) :
    ∫ x : ℝ × ℝ, mixedPosteriorWeight epsilon x ∂volume = 1 := by
  unfold mixedPosteriorWeight mixedEvidence
  rw [integral_div]
  exact div_self (mixedEvidence_pos epsilon).ne'

theorem isolatedLikelihood_eq_ambientLikelihood_comp (epsilon : ℝ) :
    isolatedLikelihood epsilon = fun z => ambientLikelihood epsilon (isolatedTubeCoordinate z) := by
  rfl

theorem continuous_sheetLikelihood (epsilon s : ℝ) :
    Continuous (sheetLikelihood epsilon s) := by
  unfold sheetLikelihood mixedEnergy mixedForward
  fun_prop

theorem continuous_isolatedLikelihood (epsilon : ℝ) :
    Continuous (isolatedLikelihood epsilon) := by
  unfold isolatedLikelihood mixedEnergy mixedForward isolatedTubeCoordinate
  fun_prop

/-- Exact local COV for every ambient observable on the isolated translation
chart.  The likelihood-specific form below is only a specialization. -/
theorem integralOn_isolatedTubeImage_eq_comp
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (f : ℝ × ℝ → ℝ) :
    ∫ x in isolatedTubeCoordinate '' s, f x ∂volume =
      ∫ z in s, f (isolatedTubeCoordinate z) ∂volume := by
  simpa only [isolatedTubeCoordinateDerivative_det, abs_one, one_mul] using
    (VPSP.P1TwoVariableTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul
      isolatedTubeCoordinate (fun _ => isolatedTubeCoordinateDerivative) s hs
      (fun z _ => (hasFDerivAt_isolatedTubeCoordinate z).hasFDerivWithinAt)
      isolatedTubeCoordinate_bijective.injective.injOn f)

theorem integrableOn_isolatedTubeImage_iff_comp
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (f : ℝ × ℝ → ℝ) :
    IntegrableOn f (isolatedTubeCoordinate '' s) volume ↔
      IntegrableOn (fun z => f (isolatedTubeCoordinate z)) s volume := by
  simpa only [isolatedTubeCoordinateDerivative_det, abs_one, one_mul] using
    (VPSP.P1TwoVariableTubeJacobian.integrableOn_image_iff_integrableOn_abs_det_fderiv_mul
      isolatedTubeCoordinate (fun _ => isolatedTubeCoordinateDerivative) s hs
      (fun z _ => (hasFDerivAt_isolatedTubeCoordinate z).hasFDerivWithinAt)
      isolatedTubeCoordinate_bijective.injective.injOn f)

theorem integralOn_isolatedTubeImage_eq
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (epsilon : ℝ) :
    ∫ x in isolatedTubeCoordinate '' s, ambientLikelihood epsilon x ∂volume =
      ∫ z in s, isolatedLikelihood epsilon z ∂volume := by
  simpa only [isolatedLikelihood_eq_ambientLikelihood_comp] using
    integralOn_isolatedTubeImage_eq_comp s hs (ambientLikelihood epsilon)

theorem integrableOn_isolatedTubeImage_iff
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (epsilon : ℝ) :
    IntegrableOn (ambientLikelihood epsilon) (isolatedTubeCoordinate '' s) volume ↔
      IntegrableOn (isolatedLikelihood epsilon) s volume := by
  simpa only [isolatedLikelihood_eq_ambientLikelihood_comp] using
    integrableOn_isolatedTubeImage_iff_comp s hs (ambientLikelihood epsilon)

/-- The actual sheet likelihood is pointwise controlled by a one-normal
Gaussian on its half-width tube. -/
theorem sheetLikelihood_le_oneNormal
    {epsilon s h : ℝ} (hepsilon : 0 < epsilon) (hh : |h| ≤ 1 / 2) :
    sheetLikelihood epsilon s h ≤
      Real.exp (-(((1 : ℝ) / 2 * |h|) ^ 2) / (2 * epsilon ^ 2)) := by
  unfold sheetLikelihood
  apply Real.exp_le_exp.mpr
  have henergy : ((1 : ℝ) / 2 * |h|) ^ 2 ≤ mixedEnergy (s, h) := by
    calc
      ((1 : ℝ) / 2 * |h|) ^ 2 = ((1 : ℝ) / 2) ^ 2 * |h| ^ 2 := by ring
      _ = h ^ 2 * (1 / 4 : ℝ) := by
        rw [sq_abs]
        ring
      _ ≤ h ^ 2 * (s ^ 2 + 1 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
        nlinarith [sq_nonneg s]
      _ ≤ mixedEnergy (s, h) := sheet_energy_lower_bound hh
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv : ((1 : ℝ) / 2 * |h|) ^ 2 / (2 * epsilon ^ 2) ≤
      mixedEnergy (s, h) / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right henergy hden.le
  calc
    -(mixedEnergy (s, h)) / (2 * epsilon ^ 2) =
        -(mixedEnergy (s, h) / (2 * epsilon ^ 2)) := by ring
    _ ≤ -(((1 : ℝ) / 2 * |h|) ^ 2 / (2 * epsilon ^ 2)) := neg_le_neg hdiv
    _ = -(((1 : ℝ) / 2 * |h|) ^ 2) / (2 * epsilon ^ 2) := by ring

/-- A genuine `O(epsilon)` local normal-mass estimate for every sheet point.
The coefficient is derived from the polynomial residual, not handed in as a
chart budget. -/
theorem sheetLikelihood_halfTube_mass_le
    {epsilon s : ℝ} (hepsilon : 0 < epsilon) :
    ∫ h in Icc (-(1 / 2 : ℝ)) (1 / 2), sheetLikelihood epsilon s h ∂volume ≤
      2 * Real.sqrt (2 * Real.pi) * epsilon := by
  let b : ℝ := ((1 : ℝ) / 2) ^ 2 / (2 * epsilon ^ 2)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  calc
    ∫ h in Icc (-(1 / 2 : ℝ)) (1 / 2), sheetLikelihood epsilon s h ∂volume ≤
        Real.sqrt (Real.pi / b) := by
      apply setIntegral_le_gaussianMass hb (Icc (-(1 / 2 : ℝ)) (1 / 2))
        measurableSet_Icc _
      · exact (continuous_sheetLikelihood epsilon s).integrableOn_Icc
      · intro h hh
        have habs : |h| ≤ 1 / 2 := abs_le.mpr hh
        have hbound := sheetLikelihood_le_oneNormal (s := s) hepsilon habs
        calc
          sheetLikelihood epsilon s h ≤
              Real.exp (-(((1 : ℝ) / 2 * |h|) ^ 2) / (2 * epsilon ^ 2)) := hbound
          _ = Real.exp (-b * h ^ 2) := by
            dsimp [b]
            congr 1
            rw [mul_pow, sq_abs]
            ring
    _ = 2 * Real.sqrt (2 * Real.pi) * epsilon := by
      dsimp [b]
      simpa using gaussianMass_halfLinearScale (show (0 : ℝ) < 1 by norm_num) hepsilon

/-- The actual isolated likelihood is pointwise controlled by a product of
two independent normal Gaussians on its half-width tube. -/
theorem isolatedLikelihood_le_twoNormal_of_abs_second_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) {z : ℝ × ℝ}
    (habsv : |z.2| ≤ 1 / 2) :
    isolatedLikelihood epsilon z ≤
      twoNormalGaussianProfile
        (((1 : ℝ) / 2) ^ 2 / (2 * epsilon ^ 2))
        (((1 : ℝ) / 2) ^ 2 / (2 * epsilon ^ 2)) z := by
  have henergy :
      ((1 : ℝ) / 2) ^ 2 * z.1 ^ 2 + ((1 : ℝ) / 2) ^ 2 * z.2 ^ 2 ≤
        mixedEnergy (isolatedTubeCoordinate z) := by
    have hlower := isolated_energy_lower_bound (u := z.1) (v := z.2) habsv
    calc
      ((1 : ℝ) / 2) ^ 2 * z.1 ^ 2 + ((1 : ℝ) / 2) ^ 2 * z.2 ^ 2 =
          (1 / 4 : ℝ) * (z.1 ^ 2 + z.2 ^ 2) := by ring
      _ ≤ mixedEnergy (isolatedTubeCoordinate z) := hlower
  unfold isolatedLikelihood twoNormalGaussianProfile
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hden : 0 < 2 * epsilon ^ 2 := by positivity
  have hdiv :
      (((1 : ℝ) / 2) ^ 2 * z.1 ^ 2 + ((1 : ℝ) / 2) ^ 2 * z.2 ^ 2) /
          (2 * epsilon ^ 2) ≤
        mixedEnergy (isolatedTubeCoordinate z) / (2 * epsilon ^ 2) :=
    div_le_div_of_nonneg_right henergy hden.le
  calc
    -(mixedEnergy (isolatedTubeCoordinate z)) / (2 * epsilon ^ 2) =
        -(mixedEnergy (isolatedTubeCoordinate z) / (2 * epsilon ^ 2)) := by ring
    _ ≤ -((((1 : ℝ) / 2) ^ 2 * z.1 ^ 2 + ((1 : ℝ) / 2) ^ 2 * z.2 ^ 2) /
          (2 * epsilon ^ 2)) := by
      exact neg_le_neg hdiv
    _ = -((((1 : ℝ) / 2) ^ 2 / (2 * epsilon ^ 2)) * z.1 ^ 2) +
          -((((1 : ℝ) / 2) ^ 2 / (2 * epsilon ^ 2)) * z.2 ^ 2) := by ring

/-- A genuine `O(epsilon²)` local mass estimate for the isolated branch.
This is the codimension contrast which any variable-rank posterior assembly
must retain. -/
theorem isolatedLikelihood_halfTube_mass_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ z in (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)),
      isolatedLikelihood epsilon z ∂volume ≤
        (2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 := by
  let b : ℝ := ((1 : ℝ) / 2) ^ 2 / (2 * epsilon ^ 2)
  let tube : Set (ℝ × ℝ) :=
    Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have htube : MeasurableSet tube := measurableSet_Icc.prod measurableSet_Icc
  have hcompact : IsCompact tube := (isCompact_Icc.prod isCompact_Icc)
  have hintegrable : IntegrableOn (isolatedLikelihood epsilon) tube volume :=
    (continuous_isolatedLikelihood epsilon).continuousOn.integrableOn_compact hcompact
  have hmajorant : Integrable (twoNormalGaussianProfile b b) volume :=
    integrable_twoNormalGaussianProfile hb hb
  calc
    ∫ z in (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)),
        isolatedLikelihood epsilon z ∂volume ≤
        ∫ z in tube, twoNormalGaussianProfile b b z ∂volume := by
      apply setIntegral_mono_on hintegrable hmajorant.integrableOn htube
      intro z hz
      have habsv : |z.2| ≤ 1 / 2 := abs_le.mpr hz.2
      simpa [tube, b] using isolatedLikelihood_le_twoNormal_of_abs_second_le hepsilon habsv
    _ ≤ ∫ z : ℝ × ℝ, twoNormalGaussianProfile b b z ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) :=
      integral_twoNormalGaussianProfile b b
    _ = (2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 := by
      have hmass := gaussianMass_halfLinearScale (show (0 : ℝ) < 1 by norm_num) hepsilon
      dsimp [b]
      rw [hmass]
      ring

/-- The codimension-two bound is an ambient statement about the original
polynomial likelihood, obtained through the actual translation chart and its
literal Jacobian. -/
theorem ambientLikelihood_isolated_halfTube_mass_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ x in isolatedTubeCoordinate ''
        (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)),
      ambientLikelihood epsilon x ∂volume ≤
        (2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 := by
  rw [integralOn_isolatedTubeImage_eq
    (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (measurableSet_Icc.prod measurableSet_Icc) epsilon]
  exact isolatedLikelihood_halfTube_mass_le hepsilon

/-- The isolated branch has an `O(epsilon²)` **actual posterior** mass on its
full normal tube.  The Gaussian prior can only decrease the likelihood, and
the chart transport is exact; hence this is not an unnormalized or
coordinate-only comparison. -/
theorem mixedPosteriorDensity_isolatedNormalTube_mass_le
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
      mixedPosteriorDensity epsilon x ∂volume ≤
        (2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 := by
  let b : ℝ := ((1 : ℝ) / 2) ^ 2 / (2 * epsilon ^ 2)
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have htube : MeasurableSet isolatedNormalTube :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hcoordinate_integrable : IntegrableOn
      (fun z => mixedPosteriorDensity epsilon (isolatedTubeCoordinate z))
      isolatedNormalTube volume := by
    apply (integrableOn_isolatedTubeImage_iff_comp isolatedNormalTube htube
      (mixedPosteriorDensity epsilon)).mp
    exact (integrable_mixedPosteriorDensity epsilon).integrableOn
  have hmajorant : Integrable (twoNormalGaussianProfile b b) volume :=
    integrable_twoNormalGaussianProfile hb hb
  calc
    ∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
        mixedPosteriorDensity epsilon x ∂volume =
        ∫ z in isolatedNormalTube,
          mixedPosteriorDensity epsilon (isolatedTubeCoordinate z) ∂volume :=
      integralOn_isolatedTubeImage_eq_comp isolatedNormalTube htube
        (mixedPosteriorDensity epsilon)
    _ ≤ ∫ z in isolatedNormalTube, twoNormalGaussianProfile b b z ∂volume := by
      apply setIntegral_mono_on hcoordinate_integrable hmajorant.integrableOn htube
      intro z hz
      have habsv : |z.2| ≤ 1 / 2 := abs_le.mpr hz.2
      calc
        mixedPosteriorDensity epsilon (isolatedTubeCoordinate z) ≤
            ambientLikelihood epsilon (isolatedTubeCoordinate z) :=
          mixedPosteriorDensity_le_ambientLikelihood epsilon _
        _ = isolatedLikelihood epsilon z := rfl
        _ ≤ twoNormalGaussianProfile b b z := by
          simpa [b] using isolatedLikelihood_le_twoNormal_of_abs_second_le hepsilon habsv
    _ ≤ ∫ z : ℝ × ℝ, twoNormalGaussianProfile b b z ∂volume := by
      apply setIntegral_le_integral hmajorant
      exact ae_of_all volume fun z => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) :=
      integral_twoNormalGaussianProfile b b
    _ = (2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 := by
      have hmass := gaussianMass_halfLinearScale (show (0 : ℝ) < 1 by norm_num) hepsilon
      dsimp [b]
      rw [hmass]
      ring

/-- A fixed tangential by `epsilon`-normal rectangle on the noncompact sheet
used to obtain a lower bound for the *same* posterior evidence. -/
def sheetEvidenceBox (epsilon : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-epsilon) epsilon

theorem mixedPosteriorDensity_sheetEvidenceBox_lower
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_half : epsilon ≤ 1 / 2)
    {z : ℝ × ℝ} (hz : z ∈ sheetEvidenceBox epsilon) :
    Real.exp (-(3 / 2 : ℝ)) ≤ mixedPosteriorDensity epsilon z := by
  obtain ⟨hs, hh⟩ := hz
  have habss : |z.1| ≤ 1 / 2 := abs_le.mpr hs
  have habsh : |z.2| ≤ epsilon := abs_le.mpr hh
  have habsh_half : |z.2| ≤ 1 / 2 := habsh.trans hepsilon_half
  have hsquare : z.1 ^ 2 ≤ 1 / 4 := by
    have := (sq_le_sq₀ (abs_nonneg z.1) (by norm_num : 0 ≤ (1 / 2 : ℝ))).mpr habss
    rw [sq_abs] at this
    norm_num at this ⊢
    exact this
  have hhsquare : z.2 ^ 2 ≤ epsilon ^ 2 := by
    have := (sq_le_sq₀ (abs_nonneg z.2) hepsilon.le).mpr habsh
    simpa [sq_abs] using this
  have hpriorEnergy : z.1 ^ 2 + z.2 ^ 2 ≤ 1 / 2 := by
    nlinarith
  have hprior : Real.exp (-(1 / 4 : ℝ)) ≤ gaussianPrior z := by
    unfold gaussianPrior
    apply Real.exp_le_exp.mpr
    linarith
  have hsheetEnergy : mixedEnergy z ≤ (5 / 2 : ℝ) * epsilon ^ 2 := by
    calc
      mixedEnergy z ≤ z.2 ^ 2 * (z.1 ^ 2 + 9 / 4) :=
        sheet_energy_upper_bound habsh_half
      _ ≤ z.2 ^ 2 * (5 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg z.2)
        nlinarith
      _ ≤ epsilon ^ 2 * (5 / 2 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hhsquare (by norm_num)
      _ = (5 / 2 : ℝ) * epsilon ^ 2 := by ring
  have hlikelihood : Real.exp (-(5 / 4 : ℝ)) ≤ ambientLikelihood epsilon z := by
    unfold ambientLikelihood
    apply Real.exp_le_exp.mpr
    have hden : 0 < 2 * epsilon ^ 2 := by positivity
    have hdiv : mixedEnergy z / (2 * epsilon ^ 2) ≤ 5 / 4 := by
      calc
        mixedEnergy z / (2 * epsilon ^ 2) ≤
            ((5 / 2 : ℝ) * epsilon ^ 2) / (2 * epsilon ^ 2) :=
          div_le_div_of_nonneg_right hsheetEnergy hden.le
        _ = 5 / 4 := by
          field_simp [ne_of_gt hepsilon]
          norm_num
    calc
      -(5 / 4 : ℝ) ≤ -(mixedEnergy z / (2 * epsilon ^ 2)) := neg_le_neg hdiv
      _ = -(mixedEnergy z) / (2 * epsilon ^ 2) := by ring
  unfold mixedPosteriorDensity
  calc
    Real.exp (-(3 / 2 : ℝ)) =
        Real.exp (-(1 / 4 : ℝ)) * Real.exp (-(5 / 4 : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ gaussianPrior z * ambientLikelihood epsilon z :=
      mul_le_mul hprior hlikelihood (Real.exp_nonneg _) (gaussianPrior_nonneg z)

/-- The real posterior evidence has a codimension-one lower scale.  This is
the denominator half of the mixed-codimension comparison and is derived on a
positive-area sheet box, not from a formal leading coefficient. -/
theorem mixedEvidence_lower_linear
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_half : epsilon ≤ 1 / 2) :
    2 * epsilon * Real.exp (-(3 / 2 : ℝ)) ≤ mixedEvidence epsilon := by
  let box : Set (ℝ × ℝ) := sheetEvidenceBox epsilon
  let lower : ℝ := Real.exp (-(3 / 2 : ℝ))
  have hbox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hcompact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hlower_nonneg : 0 ≤ lower := Real.exp_nonneg _
  have hconstant_integrable : IntegrableOn (fun _ : ℝ × ℝ => lower) box volume :=
    continuous_const.continuousOn.integrableOn_compact hcompact
  have hdensity_integrable : IntegrableOn (mixedPosteriorDensity epsilon) box volume :=
    (integrable_mixedPosteriorDensity epsilon).integrableOn
  have hbox_lower :
      (∫ z in box, lower ∂volume) ≤
        ∫ z in box, mixedPosteriorDensity epsilon z ∂volume := by
    apply setIntegral_mono_on hconstant_integrable hdensity_integrable hbox
    intro z hz
    simpa [box, lower] using
      (mixedPosteriorDensity_sheetEvidenceBox_lower hepsilon hepsilon_half hz)
  have hbox_full :
      (∫ z in box, mixedPosteriorDensity epsilon z ∂volume) ≤ mixedEvidence epsilon := by
    unfold mixedEvidence
    apply setIntegral_le_integral (integrable_mixedPosteriorDensity epsilon)
    exact ae_of_all volume fun z => mixedPosteriorDensity_nonneg epsilon z
  have hbox_volume : (volume.restrict box).real Set.univ = 2 * epsilon := by
    rw [Measure.real, Measure.restrict_apply_univ box]
    dsimp [box, sheetEvidenceBox]
    rw [Measure.volume_eq_prod]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ epsilon + epsilon)]
    ring
  have hconstant_mass : (∫ z in box, lower ∂volume) = 2 * epsilon * lower := by
    rw [MeasureTheory.integral_const, hbox_volume]
    simp [smul_eq_mul]
  calc
    2 * epsilon * Real.exp (-(3 / 2 : ℝ)) = ∫ z in box, lower ∂volume := by
      symm
      simpa [lower] using hconstant_mass
    _ ≤ ∫ z in box, mixedPosteriorDensity epsilon z ∂volume := hbox_lower
    _ ≤ mixedEvidence epsilon := hbox_full

/-- Quantitative mixed-codimension selection for the real normalized
posterior: the isolated codimension-two tube is at most linear in the noise
scale once the codimension-one sheet supplies the evidence. -/
theorem mixedPosteriorWeight_isolatedNormalTube_mass_le_linear
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_half : epsilon ≤ 1 / 2) :
    ∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
      mixedPosteriorWeight epsilon x ∂volume ≤
        ((2 * Real.sqrt (2 * Real.pi)) ^ 2 /
          (2 * Real.exp (-(3 / 2 : ℝ)))) * epsilon := by
  have hmass := mixedPosteriorDensity_isolatedNormalTube_mass_le hepsilon
  have hevidence := mixedEvidence_lower_linear hepsilon hepsilon_half
  have hevidence_pos : 0 < mixedEvidence epsilon := mixedEvidence_pos epsilon
  have hlower_pos : 0 < 2 * epsilon * Real.exp (-(3 / 2 : ℝ)) := by positivity
  calc
    ∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
        mixedPosteriorWeight epsilon x ∂volume =
        (∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
          mixedPosteriorDensity epsilon x ∂volume) / mixedEvidence epsilon := by
      unfold mixedPosteriorWeight
      rw [integral_div]
    _ ≤ (2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 / mixedEvidence epsilon :=
      div_le_div_of_nonneg_right hmass hevidence_pos.le
    _ ≤ (2 * Real.sqrt (2 * Real.pi) * epsilon) ^ 2 /
        (2 * epsilon * Real.exp (-(3 / 2 : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) hlower_pos hevidence
    _ = ((2 * Real.sqrt (2 * Real.pi)) ^ 2 /
          (2 * Real.exp (-(3 / 2 : ℝ)))) * epsilon := by
      field_simp [ne_of_gt hepsilon, ne_of_gt (Real.exp_pos (-(3 / 2 : ℝ)))]

/-- The actual normalized posterior of the explicit mixed-codimension
polynomial inverse problem suppresses the isolated codimension-two normal
tube in the small-noise limit.  The proof is a genuine numerator/denominator
comparison: its `O(epsilon²)` local tube mass is divided by the
codimension-one evidence lower bound `Omega(epsilon)`.  It does *not* assert
global convergence onto the noncompact sheet. -/
theorem mixedPosteriorWeight_isolatedNormalTube_mass_tendsto_zero :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
          mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
        mixedPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => mixedPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
        mixedPosteriorWeight epsilon x ∂volume) ≤
        ((2 * Real.sqrt (2 * Real.pi)) ^ 2 /
          (2 * Real.exp (-(3 / 2 : ℝ)))) * epsilon := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    exact mixedPosteriorWeight_isolatedNormalTube_mass_le_linear
      hepsilon.1 hepsilon.2
  have hlim : Tendsto
      (fun epsilon : ℝ =>
        ((2 * Real.sqrt (2 * Real.pi)) ^ 2 /
          (2 * Real.exp (-(3 / 2 : ℝ)))) * epsilon)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_id.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)))
  exact squeeze_zero' hnonneg hupper hlim

/-- The physical complement has a normalized Gaussian tail bound.  Unlike a
formal `complementMass` hypothesis, every term is an integral for the same
posterior that was normalized above. -/
theorem mixedPosteriorWeight_outsideNormalWindows_mass_le_tail
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilon_half : epsilon ≤ 1 / 2) :
    ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume ≤
      ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
        (2 * Real.exp (-(3 / 2 : ℝ)))) *
        (epsilon⁻¹ * Real.exp (-(9 / 32 : ℝ) * epsilon⁻¹ ^ 2)) := by
  have hmass := mixedPosteriorDensity_outsideNormalWindows_mass_le hepsilon
  have hevidence := mixedEvidence_lower_linear hepsilon hepsilon_half
  have hevidence_pos : 0 < mixedEvidence epsilon := mixedEvidence_pos epsilon
  have hprior_mass : 0 ≤ ∫ x : ℝ × ℝ, gaussianPrior x ∂volume :=
    integral_nonneg fun x => gaussianPrior_nonneg x
  have hlower_pos : 0 < 2 * epsilon * Real.exp (-(3 / 2 : ℝ)) := by positivity
  have htail_nonneg : 0 ≤ Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) :=
    Real.exp_nonneg _
  have htail_eq :
      Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) =
        Real.exp (-(9 / 32 : ℝ) * epsilon⁻¹ ^ 2) := by
    congr 1
    field_simp [ne_of_gt hepsilon]
  calc
    ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume =
        (∫ x in outsideNormalWindows, mixedPosteriorDensity epsilon x ∂volume) /
          mixedEvidence epsilon := by
      unfold mixedPosteriorWeight
      rw [integral_div]
    _ ≤ (Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) *
          ∫ x : ℝ × ℝ, gaussianPrior x ∂volume) / mixedEvidence epsilon :=
      div_le_div_of_nonneg_right hmass hevidence_pos.le
    _ ≤ (Real.exp (-(9 / 32 : ℝ) / epsilon ^ 2) *
          ∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
          (2 * epsilon * Real.exp (-(3 / 2 : ℝ))) :=
      div_le_div_of_nonneg_left (mul_nonneg htail_nonneg hprior_mass) hlower_pos hevidence
    _ = ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
          (2 * Real.exp (-(3 / 2 : ℝ)))) *
          (epsilon⁻¹ * Real.exp (-(9 / 32 : ℝ) * epsilon⁻¹ ^ 2)) := by
      rw [htail_eq]
      field_simp [ne_of_gt hepsilon, ne_of_gt (Real.exp_pos (-(3 / 2 : ℝ)))]

/-- Super-polynomial suppression of the physical outside region for the
actual normalized posterior.  Together with the isolated-tube theorem, this
closes every non-sheet branch of this explicit mixed-codimension witness. -/
theorem mixedPosteriorWeight_outsideNormalWindows_mass_tendsto_zero :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => mixedPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume) ≤
        ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
          (2 * Real.exp (-(3 / 2 : ℝ)))) *
          (epsilon⁻¹ * Real.exp (-(9 / 32 : ℝ) * epsilon⁻¹ ^ 2)) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with epsilon hepsilon
    exact mixedPosteriorWeight_outsideNormalWindows_mass_le_tail
      hepsilon.1 hepsilon.2
  have hreference : Tendsto
      (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ) < 0)))
  have hpoly : Tendsto
      (fun r : ℝ => r ^ (1 : ℕ) * Real.exp (-(9 / 32 : ℝ) * r ^ 2))
      atTop (𝓝 0) := by
    have hrpow : Tendsto
        (fun r : ℝ => r ^ (1 : ℝ) * Real.exp (-(9 / 32 : ℝ) * r ^ 2))
        atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
        (s := (1 : ℝ)) (by norm_num : (0 : ℝ) < 9 / 32)).tendsto_zero_of_tendsto hreference
    simpa using hrpow
  have htail := hpoly.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hlim : Tendsto
      (fun epsilon : ℝ =>
        ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
          (2 * Real.exp (-(3 / 2 : ℝ)))) *
          (epsilon⁻¹ * Real.exp (-(9 / 32 : ℝ) * epsilon⁻¹ ^ 2)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using htail.const_mul
      ((∫ x : ℝ × ℝ, gaussianPrior x ∂volume) /
        (2 * Real.exp (-(3 / 2 : ℝ))))
  exact squeeze_zero' hnonneg hupper hlim

/-- Overlapping physical branch descriptions are reassembled by removing the
overlap from the outside set, not by adding two copies of the posterior
density. -/
theorem mixedPosteriorWeight_isolatedTube_union_outside_mass_le
    (epsilon : ℝ) :
    ∫ x in (isolatedTubeCoordinate '' isolatedNormalTube) ∪ outsideNormalWindows,
      mixedPosteriorWeight epsilon x ∂volume ≤
      (∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
        mixedPosteriorWeight epsilon x ∂volume) +
      ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume := by
  let isolated_image : Set (ℝ × ℝ) := isolatedTubeCoordinate '' isolatedNormalTube
  let density : ℝ × ℝ → ℝ := mixedPosteriorWeight epsilon
  have hdensity : Integrable density volume := integrable_mixedPosteriorWeight epsilon
  have hnonneg : ∀ x, 0 ≤ density x := fun x => mixedPosteriorWeight_nonneg epsilon x
  have hset_eq : isolated_image ∪ outsideNormalWindows =
      isolated_image ∪ (outsideNormalWindows \ isolated_image) := by
    ext x
    simp
  calc
    ∫ x in (isolatedTubeCoordinate '' isolatedNormalTube) ∪ outsideNormalWindows,
        mixedPosteriorWeight epsilon x ∂volume =
        ∫ x in isolated_image ∪ outsideNormalWindows, density x ∂volume := by rfl
    _ = ∫ x in isolated_image ∪ (outsideNormalWindows \ isolated_image),
        density x ∂volume := by rw [← hset_eq]
    _ = (∫ x in isolated_image, density x ∂volume) +
        ∫ x in outsideNormalWindows \ isolated_image, density x ∂volume := by
      exact MeasureTheory.setIntegral_union Set.disjoint_sdiff_right
        (measurableSet_outsideNormalWindows.diff
          measurableSet_isolatedTubeCoordinate_image_isolatedNormalTube)
        hdensity.integrableOn hdensity.integrableOn
    _ ≤ (∫ x in isolated_image, density x ∂volume) +
        ∫ x in outsideNormalWindows, density x ∂volume := by
      apply add_le_add_right
      apply setIntegral_mono_set hdensity.integrableOn
      · exact Filter.Eventually.of_forall hnonneg
      · exact Filter.Eventually.of_forall fun x hx => hx.1
    _ = (∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
          mixedPosteriorWeight epsilon x ∂volume) +
        ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume := by rfl

/-- The explicit normalized posterior concentrates in the literal
codimension-one sheet tube.  This is a genuine global reassembly result for
the mixed-codimension witness: the sheet complement is covered by the two
already-controlled physical branch regions. -/
theorem mixedPosteriorWeight_sheetHalfTube_compl_mass_tendsto_zero :
    Tendsto
      (fun epsilon : ℝ =>
        ∫ x in sheetHalfTubeᶜ, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnonneg : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ ∫ x in sheetHalfTubeᶜ, mixedPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    exact integral_nonneg fun x => mixedPosteriorWeight_nonneg epsilon x
  have hupper : ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in sheetHalfTubeᶜ, mixedPosteriorWeight epsilon x ∂volume) ≤
        (∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
          mixedPosteriorWeight epsilon x ∂volume) +
        ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume := by
    filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    calc
      ∫ x in sheetHalfTubeᶜ, mixedPosteriorWeight epsilon x ∂volume ≤
          ∫ x in (isolatedTubeCoordinate '' isolatedNormalTube) ∪ outsideNormalWindows,
            mixedPosteriorWeight epsilon x ∂volume := by
        apply setIntegral_mono_set
          (integrable_mixedPosteriorWeight epsilon).integrableOn
        · exact Filter.Eventually.of_forall fun x => mixedPosteriorWeight_nonneg epsilon x
        · exact Filter.Eventually.of_forall fun x hx =>
            sheetHalfTube_compl_subset_isolatedTube_or_outsideNormalWindows hx
      _ ≤ (∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
            mixedPosteriorWeight epsilon x ∂volume) +
          ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume :=
        mixedPosteriorWeight_isolatedTube_union_outside_mass_le epsilon
  have hlim : Tendsto
      (fun epsilon : ℝ =>
        (∫ x in isolatedTubeCoordinate '' isolatedNormalTube,
          mixedPosteriorWeight epsilon x ∂volume) +
        ∫ x in outsideNormalWindows, mixedPosteriorWeight epsilon x ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    by
      have hsum := (mixedPosteriorWeight_isolatedNormalTube_mass_tendsto_zero).add
        mixedPosteriorWeight_outsideNormalWindows_mass_tendsto_zero
      simpa using hsum
  exact squeeze_zero' hnonneg hupper hlim

/-- The two branches cannot be conflated into a single fixed codimension:
the sheet derivative kills a nonzero tangent direction, while the isolated
derivative is invertible.  This explicit witness is the geometry that a
future variable-rank/coarea assembly must cover. -/
theorem mixed_codimension_derivative_witness (s : ℝ) :
    mixedForwardDerivative (sheetPoint s) (1, 0) = (0, 0) ∧
      (∃ w, mixedForwardDerivative isolatedPoint w = w) := by
  refine ⟨mixedForwardDerivative_sheet_tangent_zero s, (1, 0), ?_⟩
  exact mixedForwardDerivative_at_isolatedPoint _

end

end VPSP.P1MixedCodimensionPolynomialWitness

#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedForward_eq_zero_iff
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.hasFDerivAt_mixedForward
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedForward_sheet_normal_form
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedForward_isolated_normal_form
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.sheet_energy_lower_bound
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.isolated_energy_lower_bound
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.lowEnergy_mem_sheetHalfTube_or_isolatedNormalTubeImage
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.sheetLikelihood_halfTube_mass_le
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.isolatedLikelihood_halfTube_mass_le
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.ambientLikelihood_isolated_halfTube_mass_le
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedPosteriorDensity_isolatedNormalTube_mass_le
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedPosteriorDensity_sheetEvidenceBox_lower
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedEvidence_lower_linear
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedPosteriorWeight_isolatedNormalTube_mass_le_linear
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedPosteriorWeight_isolatedNormalTube_mass_tendsto_zero
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedPosteriorDensity_outsideNormalWindows_mass_le
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedPosteriorWeight_outsideNormalWindows_mass_le_tail
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedPosteriorWeight_outsideNormalWindows_mass_tendsto_zero
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedPosteriorWeight_isolatedTube_union_outside_mass_le
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedPosteriorWeight_sheetHalfTube_compl_mass_tendsto_zero
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.integrable_mixedPosteriorDensity
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.mixedEvidence_pos
#print axioms VPSP.P1MixedCodimensionPolynomialWitness.integral_mixedPosteriorWeight_eq_one
