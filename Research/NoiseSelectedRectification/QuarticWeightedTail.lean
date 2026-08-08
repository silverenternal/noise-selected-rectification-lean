import Research.NoiseSelectedRectification.QuarticBrenierStationarity

/-!
# Quantitative weighted-tail boundary for the coupled-quartic corrector

This file isolates elementary inequalities behind the Gaussian weighted-tail
discussion.  It does not assert existence or differentiability of the true
Brenier map, nor does it identify the formal polynomial corrector with that map.
-/

namespace VPSP.QuarticWeightedTail

noncomputable section

/-- The full `xx` Hessian entry of the formal first-order potential
`|z|²/2 + η ψ`, not merely its restriction to an axis. -/
def formalCorrectorHessianXX (η x y : ℝ) : ℝ :=
  1 - η * (6 * x ^ 2 + 6 * x * y + 5 * y ^ 2 + 11) / 8

/-- Completing the square isolates an unavoidable `x²` contribution to the
coupled quadratic part of the formal Hessian. -/
theorem coupledXX_square_completion (x y : ℝ) :
    5 * (6 * x ^ 2 + 6 * x * y + 5 * y ^ 2) =
      (5 * y + 3 * x) ^ 2 + 21 * x ^ 2 := by
  ring

theorem coupledXX_lower_bound (x y : ℝ) :
    21 * x ^ 2 / 5 ≤ 6 * x ^ 2 + 6 * x * y + 5 * y ^ 2 := by
  have hsquare : 0 ≤ (5 * y + 3 * x) ^ 2 := sq_nonneg _
  nlinarith [coupledXX_square_completion x y]

/-- A one-coordinate cylinder controls the whole `xx` entry, uniformly in
the other coordinate. -/
theorem formalCorrectorHessianXX_cylinder_bound {η : ℝ} (hη : 0 ≤ η)
    (x y : ℝ) :
    formalCorrectorHessianXX η x y ≤
      1 - η * (21 * x ^ 2 / 5 + 11) / 8 := by
  have hxy := coupledXX_lower_bound x y
  unfold formalCorrectorHessianXX
  nlinarith

/-- Any point satisfying this explicit cylinder margin has a negative `xx`
direction.  This is a sufficient bad region, not an exact characterization. -/
theorem formalCorrectorHessianXX_negative_of_cylinder_margin {η x y : ℝ}
    (hη : 0 ≤ η)
    (hmargin : 1 < η * (21 * x ^ 2 / 5 + 11) / 8) :
    formalCorrectorHessianXX η x y < 0 := by
  have hbound := formalCorrectorHessianXX_cylinder_bound hη x y
  nlinarith

/-- Squared radius of the sufficient bad cylinder when `0 < η < 8/11`. -/
def badCylinderRadiusSq (η : ℝ) : ℝ := 40 / (21 * η) - 55 / 21

theorem badCylinderRadiusSq_positive {η : ℝ} (hη : 0 < η)
    (hsmall : η < 8 / 11) :
    0 < badCylinderRadiusSq η := by
  have hηne : η ≠ 0 := ne_of_gt hη
  unfold badCylinderRadiusSq
  field_simp [hηne]
  nlinarith

/-- At and above the threshold `8/11`, loss of strict convexity has already
reached the origin; it is no longer merely a remote-tail phenomenon. -/
theorem formalCorrectorHessianXX_nonpositive_at_origin {η : ℝ}
    (hlarge : 8 / 11 ≤ η) :
    formalCorrectorHessianXX η 0 0 ≤ 0 := by
  unfold formalCorrectorHessianXX
  norm_num at hlarge ⊢
  nlinarith

/-- Outside the explicit `x` cylinder, the formal potential is nonconvex in
the `x` direction, independently of `y`. -/
theorem formalCorrectorHessianXX_negative_outside_badCylinder {η x y : ℝ}
    (hη : 0 < η)
    (hx : badCylinderRadiusSq η < x ^ 2) :
    formalCorrectorHessianXX η x y < 0 := by
  apply formalCorrectorHessianXX_negative_of_cylinder_margin (le_of_lt hη)
  have hηne : η ≠ 0 := ne_of_gt hη
  unfold badCylinderRadiusSq at hx
  field_simp [hηne] at hx ⊢
  nlinarith

/-- The Gaussian exponential evaluated at the squared bad-cylinder radius has
the exact `exp(-20/(21η))` boundary-layer exponent.  This is an algebraic
identity only; Mills-ratio estimates are stated in the companion note. -/
theorem badCylinder_exponent_identity {η : ℝ} (hη : η ≠ 0) :
    -(badCylinderRadiusSq η) / 2 = -20 / (21 * η) + 55 / 42 := by
  unfold badCylinderRadiusSq
  field_simp [hη]
  ring

/-- A conservative radius for positive definiteness of the entire formal
Hessian, based on a uniform operator bound on a Euclidean ball. -/
def safeBallRadiusSq (η : ℝ) : ℝ := 8 / (77 * η) - 58 / 77

theorem safeBallRadiusSq_positive {η : ℝ} (hη : 0 < η)
    (hsmall : η < 4 / 29) :
    0 < safeBallRadiusSq η := by
  have hηne : η ≠ 0 := ne_of_gt hη
  unfold safeBallRadiusSq
  field_simp [hηne]
  nlinarith

/-- Exact exponent attached to the conservative safe-ball radius. -/
theorem safeBall_exponent_identity {η : ℝ} (hη : η ≠ 0) :
    -(safeBallRadiusSq η) / 2 = -4 / (77 * η) + 29 / 77 := by
  unfold safeBallRadiusSq
  field_simp [hη]
  ring

/-! ## Minimal resolvent identity behind all-amplitude candidate cancellation -/

/-- Scalar spectral mode of `P_t = (I+H)(I+tH)⁻¹`. -/
def scalarPropagator (h t : ℝ) : ℝ := (1 + h) / (1 + t * h)

/-- The relation `P_t = I + (1-t)H(I+tH)⁻¹`, stated on one spectral mode. -/
theorem scalarPropagator_resolvent_relation {h t : ℝ}
    (hden : 1 + t * h ≠ 0) :
    scalarPropagator h t = 1 + (1 - t) * h / (1 + t * h) := by
  have hden' : 1 + h * t ≠ 0 := by simpa [mul_comm] using hden
  unfold scalarPropagator
  field_simp [hden, hden']
  ring

/-- The exact primitive `d[-(1-t)P_t]/dt = P_t²`.  For a symmetric Hessian,
the matrix identity follows mode by mode (and also directly by differentiating
the inverse); no truncation in the map amplitude is involved. -/
theorem scalarPropagator_square_hasPrimitiveAt {h t : ℝ}
    (hden : 1 + t * h ≠ 0) :
    HasDerivAt (fun s : ℝ => -(1 - s) * scalarPropagator h s)
      ((scalarPropagator h t) ^ 2) t := by
  have hden' : 1 + h * t ≠ 0 := by simpa [mul_comm] using hden
  have hlinear : HasDerivAt (fun s : ℝ => 1 + s * h) h t := by
    simpa only [Function.id_def, one_mul] using
      ((hasDerivAt_id t).mul_const h).const_add 1
  have hquot : HasDerivAt (fun s : ℝ => (1 + h) / (1 + s * h))
      (-(1 + h) * h / (1 + t * h) ^ 2) t := by
    have hraw := (hasDerivAt_const t (1 + h)).div hlinear hden
    rw [show (fun s : ℝ => (1 + h) / (1 + s * h)) =
      ((fun _ : ℝ => 1 + h) / (fun s : ℝ => 1 + s * h)) by rfl]
    simpa only [zero_mul, zero_sub, neg_mul] using hraw
  have honeMinus : HasDerivAt (fun s : ℝ => s - 1) 1 t :=
    (hasDerivAt_id t).sub_const 1
  have hproduct := honeMinus.mul hquot
  rw [show (fun s : ℝ => -(1 - s) * scalarPropagator h s) =
      fun s : ℝ => (s - 1) * ((1 + h) / (1 + s * h)) by
    funext s
    simp only [scalarPropagator, neg_sub]]
  have heq : (scalarPropagator h t) ^ 2 =
      1 * ((1 + h) / (1 + t * h)) +
        (t - 1) * (-(1 + h) * h / (1 + t * h) ^ 2) := by
    unfold scalarPropagator
    field_simp [hden, hden']
    ring
  exact heq ▸ hproduct

end

end VPSP.QuarticWeightedTail

#print axioms VPSP.QuarticWeightedTail.coupledXX_square_completion
#print axioms VPSP.QuarticWeightedTail.formalCorrectorHessianXX_negative_outside_badCylinder
#print axioms VPSP.QuarticWeightedTail.badCylinder_exponent_identity
#print axioms VPSP.QuarticWeightedTail.safeBall_exponent_identity
#print axioms VPSP.QuarticWeightedTail.scalarPropagator_square_hasPrimitiveAt
