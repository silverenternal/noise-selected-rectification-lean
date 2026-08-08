import Mathlib

/-!
# Exact low-dimensional obstructions for quantitative Frobenius stability

This file proves only the algebraic facts used by the QFUS counterexample gate.  It
does not assert a manifold-level stability theorem.  The contact family is written in
coordinates so that scaling dependence is explicit.  The finite suspension theorem
records the logical separation between local Frobenius defect and global return data;
it is not presented as a replacement for a smooth mapping-torus construction.
-/

namespace QFUS

abbrev Vec3 := Fin 3 → ℝ

def vec3 (x y z : ℝ) : Vec3 := ![x, y, z]

def contactX (_p : Vec3) : Vec3 := vec3 1 0 0

def contactY (a : ℝ) (p : Vec3) : Vec3 := vec3 0 1 (a * p 0)

def contactForm (a : ℝ) (p v : Vec3) : ℝ := v 2 - a * p 0 * v 1

/- The two affine increment identities certify the directional derivatives used below. -/
def dContactX (_v : Vec3) : Vec3 := 0

def dContactY (a : ℝ) (v : Vec3) : Vec3 := vec3 0 0 (a * v 0)

theorem contactX_affine_increment (p v : Vec3) (t : ℝ) :
    contactX (p + t • v) - contactX p = t • dContactX v := by
  ext i
  fin_cases i <;> simp [contactX, dContactX, vec3]

theorem contactY_affine_increment (a : ℝ) (p v : Vec3) (t : ℝ) :
    contactY a (p + t • v) - contactY a p = t • dContactY a v := by
  ext i
  fin_cases i <;> simp [contactY, dContactY, vec3]
  ring

def contactBracket (a : ℝ) (p : Vec3) : Vec3 :=
  dContactY a (contactX p) - dContactX (contactY a p)

theorem contactX_tangent (a : ℝ) (p : Vec3) :
    contactForm a p (contactX p) = 0 := by
  simp [contactForm, contactX, vec3]

theorem contactY_tangent (a : ℝ) (p : Vec3) :
    contactForm a p (contactY a p) = 0 := by
  simp [contactForm, contactY, vec3]

theorem contactBracket_eq (a : ℝ) (p : Vec3) :
    contactBracket a p = vec3 0 0 a := by
  ext i
  fin_cases i <;> simp [contactBracket, dContactY, dContactX, contactX, vec3]

theorem contactBracket_normal (a : ℝ) (p : Vec3) :
    contactForm a p (contactBracket a p) = a := by
  rw [contactBracket_eq]
  simp [contactForm, vec3]

def ExactlyInvolutive (a : ℝ) : Prop :=
  ∀ p, contactForm a p (contactBracket a p) = 0

theorem exactlyInvolutive_iff (a : ℝ) : ExactlyInvolutive a ↔ a = 0 := by
  constructor
  · intro h
    have ha := h (vec3 0 0 0)
    rw [contactBracket_normal] at ha
    exact ha
  · intro h
    subst a
    intro p
    rw [contactBracket_normal]

theorem arbitrarily_small_nonzero_contact_defect {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < |a| ∧ |a| < ε ∧ ¬ExactlyInvolutive a := by
  refine ⟨ε / 2, ?_, ?_, ?_⟩
  · rw [abs_of_pos (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith
  · rw [exactlyInvolutive_iff]
    linarith

/- Coordinate dilation in the z direction. -/
def zScale (s : ℝ) (p : Vec3) : Vec3 := vec3 (p 0) (p 1) (s * p 2)

noncomputable def zUnscale (s : ℝ) (p : Vec3) : Vec3 := vec3 (p 0) (p 1) (p 2 / s)

theorem zUnscale_zScale {s : ℝ} (hs : s ≠ 0) (p : Vec3) :
    zUnscale s (zScale s p) = p := by
  ext i
  fin_cases i <;> simp [zScale, zUnscale, vec3, hs]

theorem zScale_zUnscale {s : ℝ} (hs : s ≠ 0) (p : Vec3) :
    zScale s (zUnscale s p) = p := by
  ext i
  fin_cases i <;> simp [zScale, zUnscale, vec3]
  field_simp

noncomputable def pushZ (s : ℝ) (field : Vec3 → Vec3) (p : Vec3) : Vec3 :=
  zScale s (field (zUnscale s p))

theorem pushZ_contactX (s : ℝ) : pushZ s contactX = contactX := by
  funext p
  ext i
  fin_cases i <;> simp [pushZ, zScale, contactX, vec3]

theorem pushZ_contactY (s a : ℝ) : pushZ s (contactY a) = contactY (s * a) := by
  funext p
  ext i
  fin_cases i <;> simp [pushZ, zScale, zUnscale, contactY, vec3]
  ring

theorem pushZ_contactBracket (s a : ℝ) :
    pushZ s (contactBracket a) = contactBracket (s * a) := by
  funext p
  change zScale s (contactBracket a (zUnscale s p)) = contactBracket (s * a) p
  rw [contactBracket_eq, contactBracket_eq]
  ext i
  fin_cases i <;> simp [zScale, vec3]

theorem raw_coefficient_can_be_shrunk_by_coordinates {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, s ≠ 0 ∧ |s| < ε ∧
      pushZ s (contactY 1) = contactY s ∧ ¬ExactlyInvolutive s := by
  refine ⟨ε / 2, by linarith, ?_, ?_, ?_⟩
  · rw [abs_of_pos (by linarith)]
    linarith
  · simpa using pushZ_contactY (ε / 2) 1
  · rw [exactlyInvolutive_iff]
    linarith

/- A finite suspension records return-map data independently of local bracket defect. -/
structure FiniteSuspension where
  localDefect : ℝ
  returnMap : ZMod 2 → ZMod 2

def flipSuspension : FiniteSuspension where
  localDefect := 0
  returnMap x := x + 1

def HasTrivialReturn (model : FiniteSuspension) : Prop :=
  ∀ x, model.returnMap x = x

theorem flipSuspension_nontrivial : ¬HasTrivialReturn flipSuspension := by
  intro h
  have h0 := h 0
  norm_num [flipSuspension] at h0

theorem zero_local_defect_does_not_force_trivial_return :
    ∃ model : FiniteSuspension,
      model.localDefect = 0 ∧ ¬HasTrivialReturn model := by
  exact ⟨flipSuspension, rfl, flipSuspension_nontrivial⟩

#print axioms contactY_affine_increment
#print axioms contactBracket_normal
#print axioms exactlyInvolutive_iff
#print axioms arbitrarily_small_nonzero_contact_defect
#print axioms raw_coefficient_can_be_shrunk_by_coordinates
#print axioms zero_local_defect_does_not_force_trivial_return

end QFUS
