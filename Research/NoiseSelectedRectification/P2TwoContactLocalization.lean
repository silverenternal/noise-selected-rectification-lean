import Research.NoiseSelectedRectification.P2HighOrderContactScaling

namespace VPSP.P2TwoContactLocalization

open MeasureTheory Set Filter Topology

noncomputable section

/-- The residual with quadratic contact at `0` and quartic contact at `1`. -/
def twoContactResidual (x : ℝ) : ℝ := x ^ 2 * (x - 1) ^ 4

/-- Squared observation misfit.  Thus the contacts have likelihood orders
`epsilon^(1/2)` at zero and `epsilon^(1/4)` at one. -/
def twoContactEnergy (x : ℝ) : ℝ := (twoContactResidual x) ^ 2

def twoContactLikelihood (epsilon x : ℝ) : ℝ :=
  Real.exp (-twoContactEnergy x / (2 * epsilon ^ 2))

/-- A monomial Gaussian kernel with an explicit positive coefficient. -/
def coefficientMonomialLikelihood (c : ℝ) (k : ℕ) (epsilon x : ℝ) : ℝ :=
  Real.exp (-(c * (x ^ k) ^ 2) / (2 * epsilon ^ 2))

/-- A positive coefficient is exactly absorbed by rescaling the noise. -/
theorem coefficientMonomialLikelihood_eq_monomialLikelihood {c epsilon x : ℝ} {k : ℕ}
    (hc : 0 < c) (hepsilon : 0 < epsilon) :
    coefficientMonomialLikelihood c k epsilon x =
      P2HighOrderContactScaling.monomialLikelihood k (epsilon / Real.sqrt c) x := by
  unfold coefficientMonomialLikelihood P2HighOrderContactScaling.monomialLikelihood
  congr 1
  have hsq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
  have hsqrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have heps : epsilon ≠ 0 := hepsilon.ne'
  field_simp
  ring_nf
  rw [hsq]
  ring

/-- Exact whole-line mass of a coefficient-weighted monomial kernel.
This is the upper-bound input for any localized contribution, since restricting
a nonnegative kernel to a cutoff cannot increase its integral. -/
theorem integral_coefficientMonomialLikelihood {c epsilon : ℝ} {k : ℕ}
    (hc : 0 < c) (hk : 0 < k) (hepsilon : 0 < epsilon) :
    (∫ x : ℝ, coefficientMonomialLikelihood c k epsilon x) =
      (epsilon / Real.sqrt c) ^ ((k : ℝ)⁻¹) * P2HighOrderContactScaling.monomialConstant k := by
  rw [show (fun x : ℝ => coefficientMonomialLikelihood c k epsilon x) =
      fun x => P2HighOrderContactScaling.monomialLikelihood k (epsilon / Real.sqrt c) x by
        funext x
        exact coefficientMonomialLikelihood_eq_monomialLikelihood hc hepsilon]
  apply P2HighOrderContactScaling.integral_monomialLikelihood hk
  exact div_pos hepsilon (Real.sqrt_pos.2 hc)

theorem setIntegral_coefficientMonomialLikelihood_le {s : Set ℝ} {c epsilon : ℝ} {k : ℕ}
    (hc : 0 < c) (hk : 0 < k) (hepsilon : 0 < epsilon) :
    (∫ x : ℝ in s, coefficientMonomialLikelihood c k epsilon x) ≤
      (epsilon / Real.sqrt c) ^ ((k : ℝ)⁻¹) * P2HighOrderContactScaling.monomialConstant k := by
  have hscale : 0 < epsilon / Real.sqrt c := div_pos hepsilon (Real.sqrt_pos.2 hc)
  have hint : Integrable (coefficientMonomialLikelihood c k epsilon) := by
    rw [show coefficientMonomialLikelihood c k epsilon =
        P2HighOrderContactScaling.monomialLikelihood k (epsilon / Real.sqrt c) by
          funext x
          exact coefficientMonomialLikelihood_eq_monomialLikelihood hc hepsilon]
    exact P2HighOrderContactScaling.integrable_monomialLikelihood hk hscale
  calc
    (∫ x : ℝ in s, coefficientMonomialLikelihood c k epsilon x) ≤
        ∫ x : ℝ, coefficientMonomialLikelihood c k epsilon x :=
      MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => Real.exp_nonneg _)
    _ = _ := integral_coefficientMonomialLikelihood hc hk hepsilon

/-- Local residual comparison transfers directly to likelihood comparison.
This is deliberately pointwise: it can be integrated over any measurable cutoff
without asserting that the two local pieces exhaust the global evidence. -/
theorem coefficientKernel_le_twoContactLikelihood {c : ℝ} {k : ℕ}
    {epsilon x : ℝ} (hepsilon : 0 < epsilon)
    (hresidual : twoContactEnergy x ≤ c * (x ^ k) ^ 2) :
    coefficientMonomialLikelihood c k epsilon x ≤ twoContactLikelihood epsilon x := by
  unfold coefficientMonomialLikelihood twoContactLikelihood
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr
  linarith

theorem twoContactLikelihood_le_coefficientKernel {c : ℝ} {k : ℕ}
    {epsilon x : ℝ} (hepsilon : 0 < epsilon)
    (hresidual : c * (x ^ k) ^ 2 ≤ twoContactEnergy x) :
    twoContactLikelihood epsilon x ≤ coefficientMonomialLikelihood c k epsilon x := by
  unfold coefficientMonomialLikelihood twoContactLikelihood
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr
  linarith

/-- On any cutoff where the complementary factor is bounded, a contact of
order `k` is sandwiched by coefficient-weighted monomial kernels. -/
theorem local_contact_kernel_sandwich {a cLower cUpper : ℝ} {k : ℕ}
    {epsilon x : ℝ} (hepsilon : 0 < epsilon)
    (hlower : cLower * (x - a) ^ (2 * k) ≤ twoContactEnergy x)
    (hupper : twoContactEnergy x ≤ cUpper * (x - a) ^ (2 * k)) :
    coefficientMonomialLikelihood cUpper k epsilon (x - a) ≤ twoContactLikelihood epsilon x ∧
      twoContactLikelihood epsilon x ≤ coefficientMonomialLikelihood cLower k epsilon (x - a) := by
  constructor
  · unfold coefficientMonomialLikelihood twoContactLikelihood
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    have hpow : ((x - a) ^ k) ^ 2 = (x - a) ^ (2 * k) := by ring
    rw [hpow]
    linarith
  · unfold coefficientMonomialLikelihood twoContactLikelihood
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    have hpow : ((x - a) ^ k) ^ 2 = (x - a) ^ (2 * k) := by ring
    rw [hpow]
    linarith

/-- The two standard contact neighborhoods are disjoint, so their localized
contributions may be treated separately before any later partition-of-unity
or exterior-tail argument. -/
theorem standard_contact_neighborhoods_disjoint :
    Disjoint (Icc (-(1 / 3 : ℝ)) (1 / 3)) (Icc (2 / 3 : ℝ) (4 / 3)) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  have h0 : x ≤ 1 / 3 := hx0.2
  have h1 : 2 / 3 ≤ x := hx1.1
  norm_num at h0 h1 ⊢
  linarith

/-- The quadratic contact at zero has a concrete local residual sandwich.
The bounds arise from `2/3 ≤ |x - 1| ≤ 4/3` on the displayed neighborhood. -/
theorem zero_contact_residual_sandwich {x : ℝ}
    (hx : x ∈ Icc (-(1 / 3 : ℝ)) (1 / 3)) :
    (256 / 6561 : ℝ) * x ^ 4 ≤ twoContactEnergy x ∧
      twoContactEnergy x ≤ (65536 / 6561 : ℝ) * x ^ 4 := by
  unfold twoContactEnergy twoContactResidual
  have hxl : -(1 / 3 : ℝ) ≤ x := hx.1
  have hxu : x ≤ 1 / 3 := hx.2
  have hsqLower : (4 / 9 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith
  have hsqUpper : (x - 1) ^ 2 ≤ (16 / 9 : ℝ) := by nlinarith
  have hfourLower : (16 / 81 : ℝ) ≤ (x - 1) ^ 4 := by
    nlinarith [sq_nonneg ((x - 1) ^ 2 - 4 / 9)]
  have hfourUpper : (x - 1) ^ 4 ≤ (256 / 81 : ℝ) := by
    nlinarith [sq_nonneg (16 / 9 - (x - 1) ^ 2)]
  have hresLower : (16 / 81 : ℝ) * x ^ 2 ≤ x ^ 2 * (x - 1) ^ 4 := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hfourLower (sq_nonneg x)
  have hresUpper : x ^ 2 * (x - 1) ^ 4 ≤ (256 / 81 : ℝ) * x ^ 2 := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hfourUpper (sq_nonneg x)
  have hresNonneg : 0 ≤ x ^ 2 * (x - 1) ^ 4 := mul_nonneg (sq_nonneg _) (by positivity)
  constructor
  · calc
      (256 / 6561 : ℝ) * x ^ 4 = ((16 / 81 : ℝ) * x ^ 2) ^ 2 := by ring
      _ ≤ (x ^ 2 * (x - 1) ^ 4) ^ 2 := by
        nlinarith [sq_nonneg (x ^ 2 * (x - 1) ^ 4 - (16 / 81) * x ^ 2)]
  · calc
      (x ^ 2 * (x - 1) ^ 4) ^ 2 ≤ ((256 / 81 : ℝ) * x ^ 2) ^ 2 :=
        by nlinarith [sq_nonneg ((256 / 81) * x ^ 2 - x ^ 2 * (x - 1) ^ 4)]
      _ = (65536 / 6561 : ℝ) * x ^ 4 := by ring

/-- The quartic contact at one has the analogous local residual sandwich. -/
theorem one_contact_residual_sandwich {x : ℝ}
    (hx : x ∈ Icc (2 / 3 : ℝ) (4 / 3)) :
    (16 / 81 : ℝ) * (x - 1) ^ 8 ≤ twoContactEnergy x ∧
      twoContactEnergy x ≤ (256 / 81 : ℝ) * (x - 1) ^ 8 := by
  unfold twoContactEnergy twoContactResidual
  have hxl : (2 / 3 : ℝ) ≤ x := hx.1
  have hxu : x ≤ 4 / 3 := hx.2
  have hsqLower : (4 / 9 : ℝ) ≤ x ^ 2 := by nlinarith
  have hsqUpper : x ^ 2 ≤ (16 / 9 : ℝ) := by nlinarith
  have hresLower : (4 / 9 : ℝ) * (x - 1) ^ 4 ≤ x ^ 2 * (x - 1) ^ 4 := by
    exact mul_le_mul_of_nonneg_right hsqLower (by positivity)
  have hresUpper : x ^ 2 * (x - 1) ^ 4 ≤ (16 / 9 : ℝ) * (x - 1) ^ 4 := by
    exact mul_le_mul_of_nonneg_right hsqUpper (by positivity)
  have hresNonneg : 0 ≤ x ^ 2 * (x - 1) ^ 4 := mul_nonneg (sq_nonneg _) (by positivity)
  constructor
  · calc
      (16 / 81 : ℝ) * (x - 1) ^ 8 = ((4 / 9 : ℝ) * (x - 1) ^ 4) ^ 2 := by ring
      _ ≤ (x ^ 2 * (x - 1) ^ 4) ^ 2 := by
        nlinarith [sq_nonneg (x ^ 2 * (x - 1) ^ 4 - (4 / 9) * (x - 1) ^ 4)]
  · calc
      (x ^ 2 * (x - 1) ^ 4) ^ 2 ≤ ((16 / 9 : ℝ) * (x - 1) ^ 4) ^ 2 :=
        by nlinarith [sq_nonneg ((16 / 9) * (x - 1) ^ 4 - x ^ 2 * (x - 1) ^ 4)]
      _ = (256 / 81 : ℝ) * (x - 1) ^ 8 := by ring

set_option maxHeartbeats 800000 in
/-- Simultaneous pointwise localization of the quadratic and quartic contacts.
It is a reusable first step for comparing local evidence powers `epsilon^(1/2)`
and `epsilon^(1/4)` once cutoff integral estimates are supplied. -/
theorem two_contact_localization {epsilon x : ℝ} (hepsilon : 0 < epsilon) :
    x ∈ Icc (-(1 / 3 : ℝ)) (1 / 3) →
      coefficientMonomialLikelihood (65536 / 6561) 2 epsilon x ≤ twoContactLikelihood epsilon x ∧
        twoContactLikelihood epsilon x ≤ coefficientMonomialLikelihood (256 / 6561) 2 epsilon x := by
  intro hx
  obtain ⟨hlower, hupper⟩ := zero_contact_residual_sandwich hx
  have hlower' : (256 / 6561 : ℝ) * (x - 0) ^ (2 * 2) ≤ twoContactEnergy x := by
    norm_num
    simpa using hlower
  have hupper' : twoContactEnergy x ≤ (65536 / 6561 : ℝ) * (x - 0) ^ (2 * 2) := by
    norm_num
    simpa using hupper
  simpa using local_contact_kernel_sandwich (a := 0) (cLower := 256 / 6561)
    (cUpper := 65536 / 6561) (k := 2) hepsilon hlower' hupper'

theorem two_contact_localization_at_one {epsilon x : ℝ} (hepsilon : 0 < epsilon) :
    x ∈ Icc (2 / 3 : ℝ) (4 / 3) →
      coefficientMonomialLikelihood (256 / 81) 4 epsilon (x - 1) ≤ twoContactLikelihood epsilon x ∧
        twoContactLikelihood epsilon x ≤ coefficientMonomialLikelihood (16 / 81) 4 epsilon (x - 1) := by
  intro hx
  obtain ⟨hlower, hupper⟩ := one_contact_residual_sandwich hx
  have hlower' : (16 / 81 : ℝ) * (x - 1) ^ (2 * 4) ≤ twoContactEnergy x := by
    norm_num
    simpa using hlower
  have hupper' : twoContactEnergy x ≤ (256 / 81 : ℝ) * (x - 1) ^ (2 * 4) := by
    norm_num
    simpa using hupper
  simpa using local_contact_kernel_sandwich (a := 1) (cLower := 16 / 81)
    (cUpper := 256 / 81) (k := 4) hepsilon hlower' hupper'

/-- A rigorous cutoff upper bound for the quadratic-contact contribution.
Together with the exact monomial formula, its right side has order
`epsilon^(1/2)`. -/
theorem zero_contact_cutoff_mass_le {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x : ℝ in Icc (-(1 / 3 : ℝ)) (1 / 3), twoContactLikelihood epsilon x) ≤
      (epsilon / Real.sqrt (256 / 6561)) ^ ((2 : ℝ)⁻¹) *
        P2HighOrderContactScaling.monomialConstant 2 := by
  let s : Set ℝ := Icc (-(1 / 3 : ℝ)) (1 / 3)
  have hcont : Continuous (twoContactLikelihood epsilon) := by
    unfold twoContactLikelihood twoContactEnergy twoContactResidual
    fun_prop
  have hactual : IntegrableOn (twoContactLikelihood epsilon) s := by
    exact hcont.integrableOn_Icc
  have hcoeff : IntegrableOn (coefficientMonomialLikelihood (256 / 6561) 2 epsilon) s := by
    have hall : Integrable (coefficientMonomialLikelihood (256 / 6561) 2 epsilon) := by
      rw [show coefficientMonomialLikelihood (256 / 6561) 2 epsilon =
          P2HighOrderContactScaling.monomialLikelihood 2 (epsilon / Real.sqrt (256 / 6561)) by
            funext x
            exact coefficientMonomialLikelihood_eq_monomialLikelihood (by norm_num) hepsilon]
      exact P2HighOrderContactScaling.integrable_monomialLikelihood (by norm_num)
        (div_pos hepsilon (Real.sqrt_pos.2 (by norm_num)))
    exact hall.integrableOn
  calc
    (∫ x : ℝ in s, twoContactLikelihood epsilon x) ≤
        ∫ x : ℝ in s, coefficientMonomialLikelihood (256 / 6561) 2 epsilon x := by
      apply MeasureTheory.setIntegral_mono_on hactual hcoeff measurableSet_Icc
      intro x hx
      exact (two_contact_localization hepsilon hx).2
    _ ≤ _ := setIntegral_coefficientMonomialLikelihood_le (s := s) (by norm_num)
      (by norm_num) hepsilon

/-- A fixed positive lower profile on `|x| <= sqrt(epsilon)` gives the
matching quadratic-contact power. -/
theorem zero_contact_cutoff_mass_lower {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon ≤ 1 / 9) :
    2 * Real.exp (-(65536 / 6561 : ℝ) / 2) * Real.sqrt epsilon ≤
      ∫ x : ℝ in Icc (-(1 / 3 : ℝ)) (1 / 3), twoContactLikelihood epsilon x := by
  let t := Real.sqrt epsilon
  let s := Icc (-t) t
  let big := Icc (-(1 / 3 : ℝ)) (1 / 3)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htSq : t ^ 2 = epsilon := Real.sq_sqrt hepsilon.le
  have htBig : t ≤ 1 / 3 := (Real.sqrt_le_iff).mpr (by constructor <;> norm_num [hepsilonSmall])
  have hsub : s ⊆ big := Icc_subset_Icc (by linarith) htBig
  have hpoint : ∀ x ∈ s, Real.exp (-(65536 / 6561 : ℝ) / 2) ≤
      twoContactLikelihood epsilon x := by
    intro x hx
    have hxsq : x ^ 2 ≤ epsilon := by
      have hprod : 0 ≤ (t - x) * (t + x) := mul_nonneg (by exact sub_nonneg.mpr hx.2)
        (by linarith [hx.1])
      nlinarith
    have hxfour : x ^ 4 ≤ epsilon ^ 2 := by nlinarith [sq_nonneg (epsilon - x ^ 2)]
    have henergy : twoContactEnergy x ≤ (65536 / 6561 : ℝ) * epsilon ^ 2 := by
      exact (zero_contact_residual_sandwich (hsub hx)).2.trans
        (mul_le_mul_of_nonneg_left hxfour (by norm_num))
    apply Real.exp_le_exp.mpr
    change -(65536 / 6561 : ℝ) / 2 ≤ -twoContactEnergy x / (2 * epsilon ^ 2)
    apply (le_div_iff₀ (by positivity : 0 < 2 * epsilon ^ 2)).mpr
    nlinarith
  have hcont : Continuous (twoContactLikelihood epsilon) := by
    unfold twoContactLikelihood twoContactEnergy twoContactResidual
    fun_prop
  have hInt : IntegrableOn (twoContactLikelihood epsilon) big := hcont.integrableOn_Icc
  calc
    2 * Real.exp (-(65536 / 6561 : ℝ) / 2) * t =
        ∫ _x in s, Real.exp (-(65536 / 6561 : ℝ) / 2) := by
      rw [setIntegral_const]
      simp [s, t, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal, mul_comm]
      ring
    _ ≤ ∫ x in s, twoContactLikelihood epsilon x :=
      setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (hInt.mono_set hsub) measurableSet_Icc hpoint
    _ ≤ ∫ x in big, twoContactLikelihood epsilon x :=
      setIntegral_mono_set hInt (Eventually.of_forall (fun _ => Real.exp_nonneg _))
        (Eventually.of_forall (fun _ hx => hsub hx))

/-- The corresponding cutoff upper bound at the quartic contact. Its right
side has order `epsilon^(1/4)`. -/
theorem one_contact_cutoff_mass_le {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x : ℝ in Icc (2 / 3 : ℝ) (4 / 3), twoContactLikelihood epsilon x) ≤
      (epsilon / Real.sqrt (16 / 81)) ^ ((4 : ℝ)⁻¹) *
        P2HighOrderContactScaling.monomialConstant 4 := by
  let s : Set ℝ := Icc (2 / 3 : ℝ) (4 / 3)
  have hcont : Continuous (twoContactLikelihood epsilon) := by
    unfold twoContactLikelihood twoContactEnergy twoContactResidual
    fun_prop
  have hactual : IntegrableOn (twoContactLikelihood epsilon) s := hcont.integrableOn_Icc
  have hcoeffBase : Integrable (coefficientMonomialLikelihood (16 / 81) 4 epsilon) := by
    rw [show coefficientMonomialLikelihood (16 / 81) 4 epsilon =
        P2HighOrderContactScaling.monomialLikelihood 4 (epsilon / Real.sqrt (16 / 81)) by
          funext x
          exact coefficientMonomialLikelihood_eq_monomialLikelihood (by norm_num) hepsilon]
    exact P2HighOrderContactScaling.integrable_monomialLikelihood (by norm_num)
      (div_pos hepsilon (Real.sqrt_pos.2 (by norm_num)))
  have hcoeff : IntegrableOn (fun x => coefficientMonomialLikelihood (16 / 81) 4 epsilon (x - 1)) s := by
    exact (hcoeffBase.comp_sub_right 1).integrableOn
  calc
    (∫ x : ℝ in s, twoContactLikelihood epsilon x) ≤
        ∫ x : ℝ in s, coefficientMonomialLikelihood (16 / 81) 4 epsilon (x - 1) := by
      apply MeasureTheory.setIntegral_mono_on hactual hcoeff measurableSet_Icc
      intro x hx
      exact (two_contact_localization_at_one hepsilon hx).2
    _ ≤ ∫ x : ℝ, coefficientMonomialLikelihood (16 / 81) 4 epsilon (x - 1) :=
      MeasureTheory.setIntegral_le_integral (hcoeffBase.comp_sub_right 1)
        (Filter.Eventually.of_forall fun x => Real.exp_nonneg _)
    _ = ∫ u : ℝ, coefficientMonomialLikelihood (16 / 81) 4 epsilon u := by
      exact integral_sub_right_eq_self _ 1
    _ = _ := integral_coefficientMonomialLikelihood (by norm_num) (by norm_num) hepsilon

/-- A shrinking interval of radius `epsilon^(1/4)` gives the matching quartic
contact lower power. -/
theorem one_contact_cutoff_mass_lower {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon ≤ 1 / 81) :
    2 * Real.exp (-(256 / 81 : ℝ) / 2) * epsilon ^ ((4 : ℝ)⁻¹) ≤
      ∫ x : ℝ in Icc (2 / 3 : ℝ) (4 / 3), twoContactLikelihood epsilon x := by
  let t := epsilon ^ ((4 : ℝ)⁻¹)
  let s := Icc (1 - t) (1 + t)
  let big := Icc (2 / 3 : ℝ) (4 / 3)
  have ht : 0 ≤ t := Real.rpow_nonneg hepsilon.le _
  have htFour : t ^ 4 = epsilon := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow hepsilon.le (by norm_num)
  have htBig : t ≤ 1 / 3 := by
    by_contra h
    have hgt : 1 / 3 < t := lt_of_not_ge h
    nlinarith [sq_nonneg (t ^ 2 - (1 / 3 : ℝ) ^ 2)]
  have hsub : s ⊆ big := Icc_subset_Icc (by linarith) (by linarith)
  have hpoint : ∀ x ∈ s, Real.exp (-(256 / 81 : ℝ) / 2) ≤
      twoContactLikelihood epsilon x := by
    intro x hx
    have hyLower : -t ≤ x - 1 := by linarith [hx.1]
    have hyUpper : x - 1 ≤ t := by linarith [hx.2]
    have hySq : (x - 1) ^ 2 ≤ t ^ 2 := by
      have hprod : 0 ≤ (t - (x - 1)) * (t + (x - 1)) :=
        mul_nonneg (sub_nonneg.mpr hyUpper) (by linarith)
      nlinarith
    have hyFour : (x - 1) ^ 4 ≤ epsilon := by
      nlinarith [sq_nonneg (t ^ 2 - (x - 1) ^ 2)]
    have hyEight : (x - 1) ^ 8 ≤ epsilon ^ 2 := by
      calc
        (x - 1) ^ 8 = ((x - 1) ^ 4) ^ 2 := by ring
        _ ≤ epsilon ^ 2 := by
          simpa only [pow_two] using mul_self_le_mul_self (by positivity) hyFour
    have henergy : twoContactEnergy x ≤ (256 / 81 : ℝ) * epsilon ^ 2 := by
      exact (one_contact_residual_sandwich (hsub hx)).2.trans
        (mul_le_mul_of_nonneg_left hyEight (by norm_num))
    apply Real.exp_le_exp.mpr
    change -(256 / 81 : ℝ) / 2 ≤ -twoContactEnergy x / (2 * epsilon ^ 2)
    apply (le_div_iff₀ (by positivity : 0 < 2 * epsilon ^ 2)).mpr
    nlinarith
  have hcont : Continuous (twoContactLikelihood epsilon) := by
    unfold twoContactLikelihood twoContactEnergy twoContactResidual
    fun_prop
  have hInt : IntegrableOn (twoContactLikelihood epsilon) big := hcont.integrableOn_Icc
  calc
    2 * Real.exp (-(256 / 81 : ℝ) / 2) * t =
        ∫ _x in s, Real.exp (-(256 / 81 : ℝ) / 2) := by
      rw [setIntegral_const]
      simp only [smul_eq_mul]
      dsimp [s]
      rw [Measure.real, Real.volume_Icc]
      have hdiff : (1 + t) - (1 - t) = 2 * t := by ring
      rw [hdiff, ENNReal.toReal_ofReal (by positivity)]
      ring
    _ ≤ ∫ x in s, twoContactLikelihood epsilon x :=
      setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (hInt.mono_set hsub) measurableSet_Icc hpoint
    _ ≤ ∫ x in big, twoContactLikelihood epsilon x :=
      setIntegral_mono_set hInt (Eventually.of_forall (fun _ => Real.exp_nonneg _))
        (Eventually.of_forall (fun _ hx => hsub hx))

/-- The complement of the two fixed contact cutoffs has an explicit uniform
energy gap. This is the geometric input for an exponentially small exterior
Gaussian-prior contribution. -/
theorem exterior_two_contact_energy_gap {x : ℝ}
    (hx : x ∉ Icc (-(1 / 3 : ℝ)) (1 / 3) ∪ Icc (2 / 3 : ℝ) (4 / 3)) :
    (1 / 531441 : ℝ) ≤ twoContactEnergy x := by
  have hxA : x ∉ Icc (-(1 / 3 : ℝ)) (1 / 3) := fun h => hx (Or.inl h)
  have hxB : x ∉ Icc (2 / 3 : ℝ) (4 / 3) := fun h => hx (Or.inr h)
  have hsegments : x ≤ -(1 / 3 : ℝ) ∨ (1 / 3 ≤ x ∧ x ≤ 2 / 3) ∨ 4 / 3 ≤ x := by
    by_cases hleft : x ≤ -(1 / 3 : ℝ)
    · exact Or.inl hleft
    have hrightA : 1 / 3 < x := by
      by_contra h
      exact hxA ⟨le_of_lt (lt_of_not_ge hleft), le_of_not_gt h⟩
    by_cases hmiddle : x ≤ 2 / 3
    · exact Or.inr (Or.inl ⟨le_of_lt hrightA, hmiddle⟩)
    · right; right
      by_contra h
      exact hxB ⟨le_of_lt (lt_of_not_ge hmiddle), le_of_lt (lt_of_not_ge h)⟩
  unfold twoContactEnergy twoContactResidual
  rcases hsegments with hleft | hmiddle | hright
  · have hxsq : (1 / 9 : ℝ) ≤ x ^ 2 := by nlinarith
    have hysq : (1 / 9 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith
    have hyfour : (1 / 81 : ℝ) ≤ (x - 1) ^ 4 := by nlinarith [sq_nonneg ((x - 1) ^ 2 - 1 / 9)]
    have hr : (1 / 729 : ℝ) ≤ x ^ 2 * (x - 1) ^ 4 := by
      calc (1 / 729 : ℝ) = (1 / 9) * (1 / 81) := by norm_num
           _ ≤ x ^ 2 * (x - 1) ^ 4 := mul_le_mul hxsq hyfour (by positivity) (sq_nonneg x)
    nlinarith [sq_nonneg (x ^ 2 * (x - 1) ^ 4 - 1 / 729)]
  · have hxsq : (1 / 9 : ℝ) ≤ x ^ 2 := by nlinarith [hmiddle.1]
    have hysq : (1 / 9 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith [hmiddle.2]
    have hyfour : (1 / 81 : ℝ) ≤ (x - 1) ^ 4 := by nlinarith [sq_nonneg ((x - 1) ^ 2 - 1 / 9)]
    have hr : (1 / 729 : ℝ) ≤ x ^ 2 * (x - 1) ^ 4 := by
      calc (1 / 729 : ℝ) = (1 / 9) * (1 / 81) := by norm_num
           _ ≤ x ^ 2 * (x - 1) ^ 4 := mul_le_mul hxsq hyfour (by positivity) (sq_nonneg x)
    nlinarith [sq_nonneg (x ^ 2 * (x - 1) ^ 4 - 1 / 729)]
  · have hxsq : (1 / 9 : ℝ) ≤ x ^ 2 := by nlinarith
    have hysq : (1 / 9 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith
    have hyfour : (1 / 81 : ℝ) ≤ (x - 1) ^ 4 := by nlinarith [sq_nonneg ((x - 1) ^ 2 - 1 / 9)]
    have hr : (1 / 729 : ℝ) ≤ x ^ 2 * (x - 1) ^ 4 := by
      calc (1 / 729 : ℝ) = (1 / 9) * (1 / 81) := by norm_num
           _ ≤ x ^ 2 * (x - 1) ^ 4 := mul_le_mul hxsq hyfour (by positivity) (sq_nonneg x)
    nlinarith [sq_nonneg (x ^ 2 * (x - 1) ^ 4 - 1 / 729)]

/-- Actual exterior evidence under the fixed normalized `N(0,1)` prior.
The bound uses the probability normalization of the density after the global
energy gap has been established. -/
theorem gaussian_prior_exterior_evidence_le {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (∫ x : ℝ in (Icc (-(1 / 3 : ℝ)) (1 / 3) ∪ Icc (2 / 3 : ℝ) (4 / 3))ᶜ,
      ProbabilityTheory.gaussianPDFReal 0 1 x * twoContactLikelihood epsilon x) ≤
      Real.exp (-(1 / 531441 : ℝ) / (2 * epsilon ^ 2)) := by
  let exterior : Set ℝ := (Icc (-(1 / 3 : ℝ)) (1 / 3) ∪ Icc (2 / 3 : ℝ) (4 / 3))ᶜ
  let bound : ℝ := Real.exp (-(1 / 531441 : ℝ) / (2 * epsilon ^ 2))
  have hpdf : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hlikeCont : Continuous (twoContactLikelihood epsilon) := by
    unfold twoContactLikelihood twoContactEnergy twoContactResidual
    fun_prop
  have hlike_le_one (x : ℝ) : twoContactLikelihood epsilon x ≤ 1 := by
    unfold twoContactLikelihood
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hactual : Integrable (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x *
      twoContactLikelihood epsilon x) := by
    apply hpdf.mono' ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).mul hlikeCont.measurable).aestronglyMeasurable
    filter_upwards with x
    change ‖ProbabilityTheory.gaussianPDFReal 0 1 x * twoContactLikelihood epsilon x‖ ≤
      ProbabilityTheory.gaussianPDFReal 0 1 x
    rw [norm_mul, Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
      Real.norm_of_nonneg (by unfold twoContactLikelihood; exact Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) (hlike_le_one x)
  have hboundInt : Integrable (fun x => bound * ProbabilityTheory.gaussianPDFReal 0 1 x) :=
    hpdf.const_mul bound
  have hpoint : ∀ x ∈ exterior,
      ProbabilityTheory.gaussianPDFReal 0 1 x * twoContactLikelihood epsilon x ≤
        bound * ProbabilityTheory.gaussianPDFReal 0 1 x := by
    intro x hx
    have hgap := exterior_two_contact_energy_gap hx
    have hkernel : twoContactLikelihood epsilon x ≤ bound := by
      apply Real.exp_le_exp.mpr
      change -twoContactEnergy x / (2 * epsilon ^ 2) ≤ -(1 / 531441 : ℝ) / (2 * epsilon ^ 2)
      apply (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * epsilon ^ 2)).mpr
      linarith
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hkernel (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
  calc
    (∫ x : ℝ in exterior, ProbabilityTheory.gaussianPDFReal 0 1 x * twoContactLikelihood epsilon x) ≤
        ∫ x : ℝ in exterior, bound * ProbabilityTheory.gaussianPDFReal 0 1 x :=
      setIntegral_mono_on hactual.integrableOn hboundInt.integrableOn
        (measurableSet_Icc.union measurableSet_Icc).compl hpoint
    _ ≤ ∫ x : ℝ, bound * ProbabilityTheory.gaussianPDFReal 0 1 x :=
      MeasureTheory.setIntegral_le_integral hboundInt
        (Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_nonneg _) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))
    _ = bound := by
      rw [integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero]
      ring

/-- A concrete positive lower bound for the fixed Gaussian density on the
quartic-contact cutoff. -/
theorem gaussian_density_lower_on_one_cutoff {x : ℝ}
    (hx : x ∈ Icc (2 / 3 : ℝ) (4 / 3)) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(8 / 9 : ℝ)) ≤
      ProbabilityTheory.gaussianPDFReal 0 1 x := by
  have hsq : x ^ 2 ≤ (16 / 9 : ℝ) := by nlinarith [hx.1, hx.2]
  unfold ProbabilityTheory.gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith

end
end VPSP.P2TwoContactLocalization

#print axioms VPSP.P2TwoContactLocalization.standard_contact_neighborhoods_disjoint
#print axioms VPSP.P2TwoContactLocalization.zero_contact_residual_sandwich
#print axioms VPSP.P2TwoContactLocalization.one_contact_residual_sandwich
#print axioms VPSP.P2TwoContactLocalization.two_contact_localization
#print axioms VPSP.P2TwoContactLocalization.two_contact_localization_at_one
#print axioms VPSP.P2TwoContactLocalization.integral_coefficientMonomialLikelihood
#print axioms VPSP.P2TwoContactLocalization.zero_contact_cutoff_mass_le
#print axioms VPSP.P2TwoContactLocalization.one_contact_cutoff_mass_le
#print axioms VPSP.P2TwoContactLocalization.zero_contact_cutoff_mass_lower
#print axioms VPSP.P2TwoContactLocalization.one_contact_cutoff_mass_lower
#print axioms VPSP.P2TwoContactLocalization.exterior_two_contact_energy_gap
#print axioms VPSP.P2TwoContactLocalization.gaussian_prior_exterior_evidence_le
