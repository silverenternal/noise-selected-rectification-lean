import Mathlib

/-!
# A calibrated codimension-two quantitative Frobenius model

This file proves a restricted positive theorem for affine graph distributions of
rank two and codimension two.  The theorem is deliberately finite-dimensional:
it calibrates the normalization and the expected correction constant, but does
not claim a manifold-level stability result.

The final section gives a finite cycle-period obstruction to a global potential.
That obstruction concerns exact/global first-integral conclusions, not local
Frobenius integrability.
-/

namespace QFUS

abbrev Vec2 := ℝ × ℝ

def vecSub (u v : Vec2) : Vec2 := (u.1 - v.1, u.2 - v.2)

noncomputable def vecMidpoint (u v : Vec2) : Vec2 :=
  ((u.1 + v.1) / 2, (u.2 + v.2) / 2)

def sqNorm2 (v : Vec2) : ℝ := v.1 ^ 2 + v.2 ^ 2

theorem sqNorm2_nonneg (v : Vec2) : 0 ≤ sqNorm2 v := by
  exact add_nonneg (sq_nonneg v.1) (sq_nonneg v.2)

/- `xCross` is the coefficient of y in X's vertical part; `yCross` is the
coefficient of x in Y's vertical part.  Their difference is the vertical Levi
vector `[X,Y] mod D` in this affine graph class. -/
structure AffineCodimTwo where
  xCross : Vec2
  yCross : Vec2

def affineLevi (model : AffineCodimTwo) : Vec2 :=
  vecSub model.yCross model.xCross

def affineLeviSq (model : AffineCodimTwo) : ℝ :=
  sqNorm2 (affineLevi model)

/- `r²` makes the squared bracket defect dimensionless at geometry scale `r`. -/
def normalizedAffineDefectSq (r : ℝ) (model : AffineCodimTwo) : ℝ :=
  r ^ 2 * affineLeviSq model

def AffineInvolutive (model : AffineCodimTwo) : Prop :=
  model.yCross = model.xCross

theorem affineInvolutive_iff_levi_zero (model : AffineCodimTwo) :
    AffineInvolutive model ↔ affineLevi model = (0, 0) := by
  rcases model with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  change (y₁, y₂) = (x₁, x₂) ↔ (y₁ - x₁, y₂ - x₂) = (0, 0)
  constructor
  · intro h
    have h₁ : y₁ = x₁ := congrArg Prod.fst h
    have h₂ : y₂ = x₂ := congrArg Prod.snd h
    ext <;> simp [h₁, h₂]
  · intro h
    have h₁ : y₁ - x₁ = 0 := congrArg Prod.fst h
    have h₂ : y₂ - x₂ = 0 := congrArg Prod.snd h
    apply Prod.ext <;> simp_all <;> linarith

noncomputable def symmetrizeAffine (model : AffineCodimTwo) : AffineCodimTwo where
  xCross := vecMidpoint model.xCross model.yCross
  yCross := vecMidpoint model.xCross model.yCross

theorem symmetrizeAffine_involutive (model : AffineCodimTwo) :
    AffineInvolutive (symmetrizeAffine model) := by
  rfl

def affineCoefficientSqDist (left right : AffineCodimTwo) : ℝ :=
  sqNorm2 (vecSub right.xCross left.xCross) +
    sqNorm2 (vecSub right.yCross left.yCross)

theorem symmetrizeAffine_distance (model : AffineCodimTwo) :
    affineCoefficientSqDist model (symmetrizeAffine model) = affineLeviSq model / 2 := by
  rcases model with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  simp [affineCoefficientSqDist, symmetrizeAffine, affineLeviSq, affineLevi,
    vecMidpoint, vecSub, sqNorm2]
  ring

theorem affine_involutive_correction_lower_bound
    (model correction : AffineCodimTwo) (h : AffineInvolutive correction) :
    affineLeviSq model / 2 ≤ affineCoefficientSqDist model correction := by
  rcases model with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  rcases correction with ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
  have h₁ : v₁ = u₁ := congrArg Prod.fst h
  have h₂ : v₂ = u₂ := congrArg Prod.snd h
  subst v₁
  subst v₂
  simp [affineLeviSq, affineLevi, affineCoefficientSqDist, vecSub, sqNorm2]
  nlinarith [sq_nonneg (2 * u₁ - x₁ - y₁), sq_nonneg (2 * u₂ - x₂ - y₂)]

theorem symmetrization_is_best_integrable_correction (model : AffineCodimTwo) :
    AffineInvolutive (symmetrizeAffine model) ∧
      affineCoefficientSqDist model (symmetrizeAffine model) = affineLeviSq model / 2 ∧
      ∀ correction, AffineInvolutive correction →
        affineCoefficientSqDist model (symmetrizeAffine model) ≤
          affineCoefficientSqDist model correction := by
  refine ⟨symmetrizeAffine_involutive model, symmetrizeAffine_distance model, ?_⟩
  intro correction h
  rw [symmetrizeAffine_distance]
  exact affine_involutive_correction_lower_bound model correction h

/- A codomain O(2) action is parameterized by `c²+s²=1` and `tau²=1`;
`sigma²=1` is the induced O(2) action on the one-dimensional domain
`exteriorSquare (R²)`. -/
def orthogonalCodomainAction (c s τ : ℝ) (v : Vec2) : Vec2 :=
  (c * v.1 - τ * s * v.2, s * v.1 + τ * c * v.2)

def leviGaugeAction (c s σ τ : ℝ) (v : Vec2) : Vec2 :=
  (σ * (orthogonalCodomainAction c s τ v).1,
    σ * (orthogonalCodomainAction c s τ v).2)

theorem sqNorm2_leviGaugeAction
    (c s σ τ : ℝ) (v : Vec2)
    (hrot : c ^ 2 + s ^ 2 = 1) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    sqNorm2 (leviGaugeAction c s σ τ v) = sqNorm2 v := by
  rcases v with ⟨x, y⟩
  calc
    sqNorm2 (leviGaugeAction c s σ τ (x, y)) =
        σ ^ 2 * ((c ^ 2 + s ^ 2) * x ^ 2 + τ ^ 2 * (c ^ 2 + s ^ 2) * y ^ 2) := by
          simp [sqNorm2, leviGaugeAction, orthogonalCodomainAction]
          ring
    _ = sqNorm2 (x, y) := by simp [hrot, hσ, hτ, sqNorm2]

def normalizedLeviDefectSq (r : ℝ) (levi : Vec2) : ℝ :=
  r ^ 2 * sqNorm2 levi

theorem normalizedLeviDefectSq_gauge_invariant
    (r c s σ τ : ℝ) (levi : Vec2)
    (hrot : c ^ 2 + s ^ 2 = 1) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1) :
    normalizedLeviDefectSq r (leviGaugeAction c s σ τ levi) =
      normalizedLeviDefectSq r levi := by
  simp [normalizedLeviDefectSq, sqNorm2_leviGaugeAction c s σ τ levi hrot hσ hτ]

/- A finite period model for a global exactness obstruction. -/
structure TriangleIncrement where
  edge01 : ℝ
  edge12 : ℝ
  edge20 : ℝ

def cyclePeriod (increment : TriangleIncrement) : ℝ :=
  increment.edge01 + increment.edge12 + increment.edge20

def IsExactTriangleIncrement (increment : TriangleIncrement) : Prop :=
  ∃ f₀ f₁ f₂ : ℝ,
    increment.edge01 = f₁ - f₀ ∧
      increment.edge12 = f₂ - f₁ ∧
      increment.edge20 = f₀ - f₂

theorem exactTriangleIncrement_period_zero
    (increment : TriangleIncrement) (h : IsExactTriangleIncrement increment) :
    cyclePeriod increment = 0 := by
  rcases h with ⟨f₀, f₁, f₂, h01, h12, h20⟩
  simp [cyclePeriod, h01, h12, h20]

theorem nonzero_period_obstructs_global_potential
    (increment : TriangleIncrement) (hperiod : cyclePeriod increment ≠ 0) :
    ¬IsExactTriangleIncrement increment := by
  intro hexact
  exact hperiod (exactTriangleIncrement_period_zero increment hexact)

def unitCycleIncrement : TriangleIncrement where
  edge01 := 1
  edge12 := 1
  edge20 := 1

theorem unitCycleIncrement_has_no_global_potential :
    ¬IsExactTriangleIncrement unitCycleIncrement := by
  apply nonzero_period_obstructs_global_potential
  norm_num [cyclePeriod, unitCycleIncrement]

def addPotentialCoboundary
    (increment : TriangleIncrement) (f₀ f₁ f₂ : ℝ) : TriangleIncrement where
  edge01 := increment.edge01 + (f₁ - f₀)
  edge12 := increment.edge12 + (f₂ - f₁)
  edge20 := increment.edge20 + (f₀ - f₂)

theorem cyclePeriod_addPotentialCoboundary
    (increment : TriangleIncrement) (f₀ f₁ f₂ : ℝ) :
    cyclePeriod (addPotentialCoboundary increment f₀ f₁ f₂) = cyclePeriod increment := by
  simp [cyclePeriod, addPotentialCoboundary]
  ring

#print axioms affineInvolutive_iff_levi_zero
#print axioms symmetrization_is_best_integrable_correction
#print axioms normalizedLeviDefectSq_gauge_invariant
#print axioms nonzero_period_obstructs_global_potential
#print axioms unitCycleIncrement_has_no_global_potential
#print axioms cyclePeriod_addPotentialCoboundary

end QFUS
