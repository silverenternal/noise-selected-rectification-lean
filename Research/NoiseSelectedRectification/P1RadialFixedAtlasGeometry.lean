import Research.NoiseSelectedRectification.P1RadialIntrinsicGeometry
import Research.NoiseSelectedRectification.RadialTwistMidpointLowEnergyWideningCover
import Research.NoiseSelectedRectification.RadialTwistCausticTubeDisjointness
import Research.NoiseSelectedRectification.RadialTwistMidpointCausticLinearization
import Research.NoiseSelectedRectification.PlanarEnergyNormBridge

/-!
# Fixed normal-chart radii for the radial P1 witness

The positive radial witness had already been analysed with adaptive
squared-radius tubes.  This file isolates a separate, fixed-atlas fact that
is needed by the displayed P1 target: every positive circle has an explicit
normal-coordinate radius, independent of the noise parameter, whose image is
contained in the fixed half-spacing annulus of that circle.

This is deliberately only the *atlas-radius* component of the target.  It
does not claim the still-missing quantitative quadratic-remainder field,
near-level coverage, or the full `G_q` estimate.
-/

namespace VPSP.P1RadialFixedAtlasGeometry

open Set
open VPSP.P1RadialIntrinsicGeometry
open VPSP.GaussianRadialTwist
open VPSP.RadialTwistCausticRadiusSummability
open VPSP.RadialTwistBalancedPhaseCovering
open VPSP.RadialTwistCausticTubeDisjointness
open VPSP.RadialTwistBalancedPhaseGeometry
open VPSP.RadialTwistOUContractedMap
open VPSP.RadialTwistOUContractedCoercivity
open VPSP.RadialTwistDissipation
open VPSP.RadialTwistMidpointCausticLinearization
open VPSP.RadialTwistMidpointCausticCircleNormalRemainder
open VPSP.RadialTwistMidpointPosteriorVelocity
open VPSP.PlanarEnergyNormBridge

noncomputable section

/-- A fixed Euclidean radial chart radius for the `n`th positive caustic
circle.  Its inverse grows only linearly with the physical circle radius. -/
def positiveCausticFixedAtlasNormalRadius (n : ℕ) : ℝ :=
  1 / (8 * positiveCausticRadius Real.pi n)

theorem positiveCausticFixedAtlasNormalRadius_pos (n : ℕ) :
    0 < positiveCausticFixedAtlasNormalRadius n := by
  unfold positiveCausticFixedAtlasNormalRadius
  exact div_pos zero_lt_one (mul_pos (by norm_num)
    (positiveCausticRadius_pos Real.pi_pos n))

/-- The inverse fixed chart radius is exactly a linear geometric cost, rather
than an untracked choice supplied by local compactness. -/
theorem positiveCausticFixedAtlasNormalRadius_inv (n : ℕ) :
    (positiveCausticFixedAtlasNormalRadius n)⁻¹ =
      8 * positiveCausticRadius Real.pi n := by
  unfold positiveCausticFixedAtlasNormalRadius
  field_simp [ne_of_gt (positiveCausticRadius_pos Real.pi_pos n)]

/-- The radius part of the displayed `G_q` complexity for the fixed radial
atlas.  The source Gaussian factor is kept explicit. -/
def positiveCausticFixedAtlasRadiusComplexity (q n : ℕ) : ℝ :=
  (positiveCausticFixedAtlasNormalRadius n)⁻¹ ^ q *
    Real.exp (-(positiveCausticRadiusSq Real.pi n) / 2)

/-- Every fixed polynomial inverse-radius cost is summable against the true
Gaussian tail of the radial circles.  Consequently the fixed atlas radius
constructed above is not the obstruction to the radial `G_q` condition; any
remaining failure must come from the quantitative remainder or coverage
parts of that condition. -/
theorem summable_positiveCausticFixedAtlasRadiusComplexity (q : ℕ) :
    Summable (positiveCausticFixedAtlasRadiusComplexity q) := by
  have hbase : Summable (fun n : ℕ ↦ (n : ℝ) ^ q * Real.exp (-(n : ℝ))) := by
    simpa only [one_mul, neg_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul q (by norm_num : (0 : ℝ) < 1))
  have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ q *
      Real.exp (-((n + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff 1).2 hbase
  have hshift' : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ q *
      Real.exp (-(n : ℝ))) := by
    refine (hshift.mul_left (Real.exp 1)).congr ?_
    intro n
    push_cast
    rw [show -(n : ℝ) = 1 + -((n : ℝ) + 1) by ring, Real.exp_add]
    ring
  let C : ℝ := 8 ^ q * 7 ^ q * Real.exp (-(5 : ℝ) / 2)
  have hmajorant : Summable (fun n : ℕ ↦
      C * (((n : ℝ) + 1) ^ q * Real.exp (-(n : ℝ)))) :=
    hshift'.mul_left C
  apply hmajorant.of_nonneg_of_le
  · intro n
    unfold positiveCausticFixedAtlasRadiusComplexity
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr
      (positiveCausticFixedAtlasNormalRadius_pos n).le) _)
      (Real.exp_nonneg _)
  · intro n
    let r := positiveCausticRadius Real.pi n
    let R := positiveCausticRadiusSq Real.pi n
    have hR : R = 5 + 2 * (n : ℝ) := by
      unfold R positiveCausticRadiusSq
      field_simp [Real.pi_ne_zero]
      ring
    have hRfour : 4 ≤ R := by
      simpa [R] using positiveCausticRadiusSq_ge_four Real.pi_pos n
    have hr : 0 < r := by
      simpa [r] using positiveCausticRadius_pos Real.pi_pos n
    have hrsq : r ^ 2 = R := by
      simpa [r, R] using positiveCausticRadius_sq Real.pi_pos n
    have hrleR : r ≤ R := by
      have hsquare : r ^ 2 ≤ R ^ 2 := by
        rw [hrsq]
        nlinarith
      exact (sq_le_sq₀ hr.le (by linarith [hRfour])).mp hsquare
    have hRle : R ≤ 7 * ((n : ℝ) + 1) := by
      rw [hR]
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hpoly : (8 * r) ^ q ≤ (8 * (7 * ((n : ℝ) + 1))) ^ q := by
      apply pow_le_pow_left₀
      · positivity
      · calc
          8 * r ≤ 8 * R := by gcongr
          _ ≤ 8 * (7 * ((n : ℝ) + 1)) := by gcongr
    have hexp : Real.exp (-(R) / 2) =
        Real.exp (-(5 : ℝ) / 2) * Real.exp (-(n : ℝ)) := by
      rw [hR]
      rw [← Real.exp_add]
      congr 1
      ring
    unfold positiveCausticFixedAtlasRadiusComplexity
    rw [positiveCausticFixedAtlasNormalRadius_inv]
    change (8 * r) ^ q * Real.exp (-R / 2) ≤
      C * (((n : ℝ) + 1) ^ q * Real.exp (-(n : ℝ)))
    calc
      (8 * r) ^ q * Real.exp (-R / 2) ≤
          (8 * (7 * ((n : ℝ) + 1))) ^ q * Real.exp (-R / 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ = C * (((n : ℝ) + 1) ^ q * Real.exp (-(n : ℝ))) := by
        rw [hexp]
        simp only [C, mul_pow]
        ring

private theorem radiusSquared_smul (a : ℝ) (x : ℝ × ℝ) :
    radiusSquared (a • x) = a ^ 2 * radiusSquared x := by
  simp [radiusSquared, smul_eq_mul]
  ring

/-- A normal displacement in the fixed chart lies in the literal
half-spacing squared-radius annulus.  This is a geometric, noise-independent
normal-coordinate inclusion. -/
theorem fixedAtlasNormalWindow_mem_integerCausticRadiusTube
    (n : ℕ) (x : ℝ × ℝ)
    (hx : radiusSquared x = positiveCausticRadius Real.pi n ^ 2)
    {h : ℝ} (hh : |h| ≤ positiveCausticFixedAtlasNormalRadius n) :
    radiusSquared
        (((positiveCausticRadius Real.pi n + h) /
          positiveCausticRadius Real.pi n) • x) ∈
      integerCausticRadiusTube Real.pi (1 / 2) (n : ℤ) := by
  let r := positiveCausticRadius Real.pi n
  have hr : 0 < r := by simpa [r] using positiveCausticRadius_pos Real.pi_pos n
  have hr2 : 4 ≤ r ^ 2 := by
    nlinarith [positiveCausticRadius_ge_two Real.pi_pos n]
  have hh' : |h| ≤ 1 / (8 * r) := by
    simpa [positiveCausticFixedAtlasNormalRadius, r] using hh
  have habs : |2 * r * h + h ^ 2| ≤ 1 / 2 := by
    have hlin : |2 * r * h| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hr)]
      calc
        2 * r * |h| ≤ 2 * r * (1 / (8 * r)) := by gcongr
        _ = 1 / 4 := by
          field_simp [ne_of_gt hr]
          ring
    have hquad : |h ^ 2| ≤ 1 / 64 := by
      rw [abs_of_nonneg (sq_nonneg h)]
      have hsq : h ^ 2 ≤ (1 / (8 * r)) ^ 2 := by
        rw [show h ^ 2 = |h| ^ 2 by rw [sq_abs]]
        have hnonneg : 0 ≤ 1 / (8 * r) := by positivity
        have hdiff : 0 ≤ (1 / (8 * r) - |h|) * (1 / (8 * r) + |h|) :=
          mul_nonneg (sub_nonneg.mpr hh') (add_nonneg hnonneg (abs_nonneg _))
        nlinarith
      have hsmall : 1 / (8 * r) ≤ 1 / 8 := by
        apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
        nlinarith [positiveCausticRadius_ge_two Real.pi_pos n]
      have hsquares : (1 / (8 * r)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        have hnonneg : 0 ≤ 1 / (8 * r) := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hsmall)
          (add_nonneg hnonneg (by norm_num : (0 : ℝ) ≤ 1 / 8))]
      calc
        h ^ 2 ≤ (1 / (8 * r)) ^ 2 := hsq
        _ ≤ (1 / 8 : ℝ) ^ 2 := hsquares
        _ = 1 / 64 := by norm_num
    calc
      |2 * r * h + h ^ 2| ≤ |2 * r * h| + |h ^ 2| := abs_add_le _ _
      _ ≤ 1 / 4 + 1 / 64 := add_le_add hlin hquad
      _ ≤ 1 / 2 := by norm_num
  rw [integerCausticRadiusTube, mem_Icc]
  have hradius : r ^ 2 = integerCausticRadiusSq Real.pi (n : ℤ) := by
    rw [positiveCausticRadius_sq Real.pi_pos n, integerCausticRadiusSq_ofNat]
  have hscale : (r + h) / r = (positiveCausticRadius Real.pi n + h) /
      positiveCausticRadius Real.pi n := by rfl
  rw [← hscale, radiusSquared_smul, hx]
  have hR : ((r + h) / r) ^ 2 * r ^ 2 - r ^ 2 = 2 * r * h + h ^ 2 := by
    field_simp [ne_of_gt hr]
    ring
  have hinterval : r ^ 2 - 1 / 2 ≤ ((r + h) / r) ^ 2 * r ^ 2 ∧
      ((r + h) / r) ^ 2 * r ^ 2 ≤ r ^ 2 + 1 / 2 := by
    have hbounds := (abs_le.mp habs)
    constructor <;> linarith [hR, hbounds.1, hbounds.2]
  rw [← hradius]
  exact hinterval

/-- The fixed radial atlas also carries a genuine circle-uniform quadratic
normal form.  The usable window is the minimum of the explicit spacing radius
and the analytically certified local remainder window.  No growth estimate
for the resulting remainder constant is claimed here; that is precisely the
remaining `L_n` summability problem in P1. -/
theorem exists_positiveCaustic_fixedAtlas_quadratic_remainder (n : ℕ) :
    ∃ C > 0, ∃ ρ > 0, ρ ≤ positiveCausticFixedAtlasNormalRadius n ∧
      ∀ (x : ℝ × ℝ), radiusSquared x = positiveCausticRadius Real.pi n ^ 2 →
        ∀ h : ℝ, |h| ≤ ρ →
          ‖midpointInterpolation Real.pi
              (((positiveCausticRadius Real.pi n + h) /
                positiveCausticRadius Real.pi n) • x) -
              midpointInterpolation Real.pi x -
              causticLinearization Real.pi x
                ((h / positiveCausticRadius Real.pi n) • x)‖ ≤
            C * |h| ^ 2 := by
  let r := positiveCausticRadius Real.pi n
  have hr : 0 < r := by simpa [r] using positiveCausticRadius_pos Real.pi_pos n
  have hradius : r ^ 2 ∈ midpointCausticRadiusSqSet Real.pi := by
    rw [positiveCausticRadius_sq Real.pi_pos n]
    exact positiveCausticRadiusSq_mem Real.pi_pos n
  obtain ⟨C, hC, δ, hδ, hrem⟩ :=
    exists_circleUniform_intrinsicNormal_quadratic_remainder (ne_of_gt hr) hradius
  refine ⟨C, hC, min δ (positiveCausticFixedAtlasNormalRadius n),
    lt_min hδ (positiveCausticFixedAtlasNormalRadius_pos n), min_le_right _ _, ?_⟩
  intro x hx h hh
  have hhδ : |h| ≤ δ := hh.trans (min_le_left _ _)
  simpa [r] using hrem x hx h hhδ

/-- The fixed half-spacing annulus attached to a positive caustic circle. -/
def positiveFixedAtlasAnnulus (n : ℕ) : Set (ℝ × ℝ) :=
  {x | radiusSquared x ∈ integerCausticRadiusTube Real.pi (1 / 2) (n : ℤ)}

/-- Fixed annuli of distinct positive circles are disjoint.  This records an
actual overlap multiplicity of one for the radial fixed atlas, rather than
using the adaptive-tube disjointness theorem with a noise-dependent width. -/
theorem disjoint_positiveFixedAtlasAnnulus {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (positiveFixedAtlasAnnulus m) (positiveFixedAtlasAnnulus n) := by
  rw [Set.disjoint_left]
  intro x hxm hxn
  change radiusSquared x ∈ integerCausticRadiusTube Real.pi (1 / 2) (m : ℤ) at hxm
  change radiusSquared x ∈ integerCausticRadiusTube Real.pi (1 / 2) (n : ℤ) at hxn
  rw [integerCausticRadiusTube, mem_Icc] at hxm hxn
  have hmn' : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hmn
  have hgap := abs_integerCausticRadiusSq_sub_ge Real.pi_pos hmn'
  have hnear : |integerCausticRadiusSq Real.pi (n : ℤ) -
      integerCausticRadiusSq Real.pi (m : ℤ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hxm.1, hxm.2, hxn.1, hxn.2]
  have hspacing : 2 * Real.pi / Real.pi = 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hspacing] at hgap
  linarith

/-- Image of the explicit fixed normal chart around one circle.  Angular
points live on the physical circle and `h` is the radial normal coordinate. -/
def positiveFixedAtlasNormalImage (n : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ (x : ℝ × ℝ) (h : ℝ),
    radiusSquared x = positiveCausticRadius Real.pi n ^ 2 ∧
    |h| ≤ positiveCausticFixedAtlasNormalRadius n ∧
    z = ((positiveCausticRadius Real.pi n + h) /
      positiveCausticRadius Real.pi n) • x}

/-- The actual fixed chart images are disjoint.  Together with
`fixedAtlasNormalWindow_mem_integerCausticRadiusTube`, this is the radial
fixed-atlas overlap statement; it does not rely on a selected posterior
series. -/
theorem disjoint_positiveFixedAtlasNormalImage {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (positiveFixedAtlasNormalImage m) (positiveFixedAtlasNormalImage n) := by
  exact (disjoint_positiveFixedAtlasAnnulus hmn).mono
    (show positiveFixedAtlasNormalImage m ⊆ positiveFixedAtlasAnnulus m by
      intro z hz
      rcases hz with ⟨x, h, hx, hh, rfl⟩
      exact fixedAtlasNormalWindow_mem_integerCausticRadiusTube m x hx hh)
    (show positiveFixedAtlasNormalImage n ⊆ positiveFixedAtlasAnnulus n by
      intro z hz
      rcases hz with ⟨x, h, hx, hh, rfl⟩
      exact fixedAtlasNormalWindow_mem_integerCausticRadiusTube n x hx hh)

/-! ## A fixed near-level cover -/

/-- The regular core retained by the fixed radial atlas.  It contains the
origin branch and is disjoint from the first physical half-spacing annulus. -/
def fixedAtlasOriginCore : Set (ℝ × ℝ) :=
  {x | radiusSquared x < 1 / 2}

/-- All fixed physical phase annuli, indexed by the exact integer phase
lattice.  Nonphysical negative-index annuli are harmlessly empty in the
nonnegative squared-radius domain; keeping the full lattice makes the phase
separation theorem genuinely global. -/
def fixedAtlasIntegerAnnulusUnion : Set (ℝ × ℝ) :=
  ⋃ n : ℤ, {x | radiusSquared x ∈ integerCausticRadiusTube Real.pi (1 / 2) n}

/-- A small-output preimage of the *actual zero-noise midpoint map* is
covered by the fixed origin core and fixed phase annuli.  This is the
near-level-set coverage component of the radial P1 atlas.  The proof uses the
exact zero-refresh specialization of the contracted energy identity and the
global all-integer phase separation; it is not inferred from the adaptive
posterior cover. -/
theorem midpointSmallNorm_subset_fixedAtlasCover :
    {x | ‖midpointInterpolation Real.pi x‖ < 1 / 4} ⊆
      fixedAtlasOriginCore ∪ fixedAtlasIntegerAnnulusUnion := by
  intro x hx
  by_cases hcore : x ∈ fixedAtlasOriginCore
  · exact Or.inl hcore
  · right
    by_contra hnot
    have hout : ∀ n : ℤ,
        radiusSquared x ∉ integerCausticRadiusTube Real.pi (1 / 2) n := by
      intro n hn
      apply hnot
      rw [fixedAtlasIntegerAnnulusUnion, Set.mem_iUnion]
      exact ⟨n, hn⟩
    have hgood : goodHalfAnglePhase Real.pi
        (Real.sin (Real.pi * (1 / 2 : ℝ) / 2)) x :=
      goodHalfAnglePhase_of_not_mem_integerCausticRadiusTube
        Real.pi_pos (by norm_num) (by nlinarith [Real.pi_pos]) hout
    have hsin : (1 / 2 : ℝ) ≤ Real.sin (Real.pi * (1 / 2 : ℝ) / 2) := by
      have h := Real.mul_le_sin (x := Real.pi * (1 / 2 : ℝ) / 2)
        (by positivity) (by nlinarith [Real.pi_pos])
      convert h using 1
      field_simp [Real.pi_ne_zero]
    have hsigma0 : 0 ≤ Real.sin (Real.pi * (1 / 2 : ℝ) / 2) :=
      (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hsin
    have henergy := goodHalfAnglePhase_energy_lower
      (κ := Real.pi) (c := 0) (t := (1 / 2 : ℝ))
      (sigma := Real.sin (Real.pi * (1 / 2 : ℝ) / 2))
      (by norm_num) (by norm_num) (by norm_num) hsigma0 hgood
    have hcoef : (1 / 4 : ℝ) ≤
        4 * contractedIdentityCoefficient 0 (1 / 2 : ℝ) * (1 / 2 : ℝ) *
          Real.sin (Real.pi * (1 / 2 : ℝ) / 2) ^ 2 := by
      unfold contractedIdentityCoefficient ouRetainedScale
      have hsq : (1 / 2 : ℝ) ^ 2 ≤
          Real.sin (Real.pi * (1 / 2 : ℝ) / 2) ^ 2 := by
        exact (sq_le_sq₀ (by norm_num) hsigma0).mpr hsin
      norm_num at hsq ⊢
      linarith
    have hRnonneg : 0 ≤ radiusSquared x := by
      unfold radiusSquared
      positivity
    have hmidpoint :
        radiusSquared (ouContractedInterpolation Real.pi 0 (1 / 2 : ℝ) x) =
          radiusSquared (midpointInterpolation Real.pi x) := by
      rw [ouContractedInterpolation_zero,
        midpointInterpolation_eq_straightInterpolation]
    have hsmallEnergy : radiusSquared (midpointInterpolation Real.pi x) < 1 / 8 := by
      have hnormsq : ‖midpointInterpolation Real.pi x‖ ^ 2 < (1 / 4 : ℝ) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hx
      have hbridge := radiusSquared_le_two_productNormSq (midpointInterpolation Real.pi x)
      nlinarith
    have houtsideCore : 1 / 2 ≤ radiusSquared x := by
      change ¬ radiusSquared x < 1 / 2 at hcore
      linarith
    have hlargeEnergy : (1 / 8 : ℝ) ≤ radiusSquared (midpointInterpolation Real.pi x) := by
      rw [hmidpoint] at henergy
      have hfactor : (1 / 4 : ℝ) * radiusSquared x ≤
          4 * contractedIdentityCoefficient 0 (1 / 2 : ℝ) * (1 / 2 : ℝ) *
            Real.sin (Real.pi * (1 / 2 : ℝ) / 2) ^ 2 * radiusSquared x := by
        exact mul_le_mul_of_nonneg_right hcoef hRnonneg
      nlinarith
    linarith

end

end VPSP.P1RadialFixedAtlasGeometry

#print axioms VPSP.P1RadialFixedAtlasGeometry.positiveCausticFixedAtlasNormalRadius_inv
#print axioms VPSP.P1RadialFixedAtlasGeometry.summable_positiveCausticFixedAtlasRadiusComplexity
#print axioms VPSP.P1RadialFixedAtlasGeometry.fixedAtlasNormalWindow_mem_integerCausticRadiusTube
#print axioms VPSP.P1RadialFixedAtlasGeometry.exists_positiveCaustic_fixedAtlas_quadratic_remainder
#print axioms VPSP.P1RadialFixedAtlasGeometry.disjoint_positiveFixedAtlasAnnulus
#print axioms VPSP.P1RadialFixedAtlasGeometry.disjoint_positiveFixedAtlasNormalImage
#print axioms VPSP.P1RadialFixedAtlasGeometry.midpointSmallNorm_subset_fixedAtlasCover
