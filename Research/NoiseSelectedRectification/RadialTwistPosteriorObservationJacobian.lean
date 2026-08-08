import Mathlib.Analysis.Calculus.FDeriv.Partial
import Research.NoiseSelectedRectification.RadialTwistPosteriorKernelObservationDerivative

/-!
# Fixed-refresh observation-Jacobian interface for the exact posterior velocity

The kernel module proves the four scalar coordinate-line derivatives of the
actual posterior velocity.  This module packages them into a single linear
operator on the observation plane, without silently upgrading coordinate-line
information to Fréchet differentiability.  The upgrade is available only
under the explicit continuity of both partial-operator fields required by
Mathlib's `hasStrictFDerivAt_uncurry_coprod` theorem.
-/

namespace VPSP.RadialTwistPosteriorObservationJacobian

open Filter Topology
open VPSP.RadialTwistPositiveNoiseVelocity
open VPSP.RadialTwistPosteriorKernelObservationDerivative

noncomputable section

/-- The two genuine derivatives of the posterior velocity along the first
observation coordinate, collected as one planar column. -/
def posteriorVelocityObservationColumnFst (κ c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun q : ℝ => (posteriorVelocity κ c t (q, z.2)).1) z.1,
    deriv (fun q : ℝ => (posteriorVelocity κ c t (q, z.2)).2) z.1)

/-- The two genuine derivatives of the posterior velocity along the second
observation coordinate, collected as one planar column. -/
def posteriorVelocityObservationColumnSnd (κ c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun q : ℝ => (posteriorVelocity κ c t (z.1, q)).1) z.2,
    deriv (fun q : ℝ => (posteriorVelocity κ c t (z.1, q)).2) z.2)

/-- The first coordinate-line derivative, written as a continuous linear map
from scalar increments to planar velocity increments. -/
def posteriorVelocityObservationPartialFst (κ c t : ℝ) (z : ℝ × ℝ) :
    ℝ →L[ℝ] ℝ × ℝ :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (posteriorVelocityObservationColumnFst κ c t z)

/-- The second coordinate-line derivative, written as a continuous linear map
from scalar increments to planar velocity increments. -/
def posteriorVelocityObservationPartialSnd (κ c t : ℝ) (z : ℝ × ℝ) :
    ℝ →L[ℝ] ℝ × ℝ :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (posteriorVelocityObservationColumnSnd κ c t z)

/-- The candidate complete observation Jacobian.  This is an exact linear
assembly of the four scalar entries; it is not called `fderiv` until the
separate continuity hypotheses below have been discharged. -/
def posteriorVelocityObservationJacobian (κ c t : ℝ) (z : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (posteriorVelocityObservationColumnFst κ c t z) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (posteriorVelocityObservationColumnSnd κ c t z)

@[simp] theorem posteriorVelocityObservationPartialFst_apply
    (κ c t : ℝ) (z : ℝ × ℝ) (r : ℝ) :
    posteriorVelocityObservationPartialFst κ c t z r =
      r • posteriorVelocityObservationColumnFst κ c t z := by
  simp [posteriorVelocityObservationPartialFst]

@[simp] theorem posteriorVelocityObservationPartialSnd_apply
    (κ c t : ℝ) (z : ℝ × ℝ) (r : ℝ) :
    posteriorVelocityObservationPartialSnd κ c t z r =
      r • posteriorVelocityObservationColumnSnd κ c t z := by
  simp [posteriorVelocityObservationPartialSnd]

@[simp] theorem posteriorVelocityObservationJacobian_apply
    (κ c t : ℝ) (z h : ℝ × ℝ) :
    posteriorVelocityObservationJacobian κ c t z h =
      h.1 • posteriorVelocityObservationColumnFst κ c t z +
        h.2 • posteriorVelocityObservationColumnSnd κ c t z := by
  simp [posteriorVelocityObservationJacobian]

/-- Applying the assembled operator to the first coordinate basis vector
recovers the first genuine coordinate-line derivative column. -/
@[simp] theorem posteriorVelocityObservationJacobian_apply_fstBasis
    (κ c t : ℝ) (z : ℝ × ℝ) :
    posteriorVelocityObservationJacobian κ c t z (1, 0) =
      posteriorVelocityObservationColumnFst κ c t z := by
  simp [posteriorVelocityObservationJacobian]

/-- Applying the assembled operator to the second coordinate basis vector
recovers the second genuine coordinate-line derivative column. -/
@[simp] theorem posteriorVelocityObservationJacobian_apply_sndBasis
    (κ c t : ℝ) (z : ℝ × ℝ) :
    posteriorVelocityObservationJacobian κ c t z (0, 1) =
      posteriorVelocityObservationColumnSnd κ c t z := by
  simp [posteriorVelocityObservationJacobian]

/-- The first assembled column is the actual derivative of the complete
planar posterior velocity along the first observation line. -/
theorem hasDerivAt_posteriorVelocity_observationFst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    HasDerivAt
      (fun q : ℝ => posteriorVelocity κ c t (q, z.2))
      (posteriorVelocityObservationColumnFst κ c t z) z.1 := by
  have hfst := hasDerivAt_posteriorVelocity_fst_fst (κ := κ) hc ht z
  have hsnd := hasDerivAt_posteriorVelocity_fst_snd (κ := κ) hc ht z
  change HasDerivAt _
    (deriv (fun q : ℝ => (posteriorVelocity κ c t (q, z.2)).1) z.1,
      deriv (fun q : ℝ => (posteriorVelocity κ c t (q, z.2)).2) z.1) z.1
  rw [hfst.deriv, hsnd.deriv]
  exact hfst.prodMk hsnd

/-- The second assembled column is the actual derivative of the complete
planar posterior velocity along the second observation line. -/
theorem hasDerivAt_posteriorVelocity_observationSnd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    HasDerivAt
      (fun q : ℝ => posteriorVelocity κ c t (z.1, q))
      (posteriorVelocityObservationColumnSnd κ c t z) z.2 := by
  have hfst := hasDerivAt_posteriorVelocity_snd_fst (κ := κ) hc ht z
  have hsnd := hasDerivAt_posteriorVelocity_snd_snd (κ := κ) hc ht z
  change HasDerivAt _
    (deriv (fun q : ℝ => (posteriorVelocity κ c t (z.1, q)).1) z.2,
      deriv (fun q : ℝ => (posteriorVelocity κ c t (z.1, q)).2) z.2) z.2
  rw [hfst.deriv, hsnd.deriv]
  exact hfst.prodMk hsnd

/-- The first coordinate-line derivative in Fréchet form. -/
theorem hasFDerivAt_posteriorVelocity_observationFst
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    HasFDerivAt
      (fun q : ℝ => posteriorVelocity κ c t (q, z.2))
      (posteriorVelocityObservationPartialFst κ c t z) z.1 := by
  have h := hasDerivAt_posteriorVelocity_observationFst (κ := κ) hc ht z
  rw [hasFDerivAt_iff_hasDerivAt]
  simpa [posteriorVelocityObservationPartialFst] using h

/-- The second coordinate-line derivative in Fréchet form. -/
theorem hasFDerivAt_posteriorVelocity_observationSnd
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ) :
    HasFDerivAt
      (fun q : ℝ => posteriorVelocity κ c t (z.1, q))
      (posteriorVelocityObservationPartialSnd κ c t z) z.2 := by
  have h := hasDerivAt_posteriorVelocity_observationSnd (κ := κ) hc ht z
  rw [hasFDerivAt_iff_hasDerivAt]
  simpa [posteriorVelocityObservationPartialSnd] using h

/-- Conditional full Fréchet differentiability interface.  The two
continuity hypotheses are exactly the missing analytic bridge from the four
pointwise coordinate-line identities to a two-dimensional derivative; they
must not be replaced by local Lipschitzness or a.e. differentiability. -/
theorem hasStrictFDerivAt_posteriorVelocity_of_observationPartialsContinuousAt
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ)
    (hfst : ContinuousAt (fun w : ℝ × ℝ => posteriorVelocityObservationPartialFst κ c t w) z)
    (hsnd : ContinuousAt (fun w : ℝ × ℝ => posteriorVelocityObservationPartialSnd κ c t w) z) :
    HasStrictFDerivAt (posteriorVelocity κ c t)
      (posteriorVelocityObservationJacobian κ c t z) z := by
  let f : ℝ → ℝ → ℝ × ℝ := fun x y => posteriorVelocity κ c t (x, y)
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ × ℝ := fun x y =>
    posteriorVelocityObservationPartialFst κ c t (x, y)
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ × ℝ := fun x y =>
    posteriorVelocityObservationPartialSnd κ c t (x, y)
  have hd₁ : ∀ᶠ w in 𝓝 z, HasFDerivAt (f · w.2) (↿f₁ w) w.1 := by
    filter_upwards with w
    change HasFDerivAt
      (fun x : ℝ => posteriorVelocity κ c t (x, w.2))
      (posteriorVelocityObservationPartialFst κ c t w) w.1
    exact hasFDerivAt_posteriorVelocity_observationFst (κ := κ) hc ht w
  have hd₂ : ∀ᶠ w in 𝓝 z, HasFDerivAt (f w.1 ·) (↿f₂ w) w.2 := by
    filter_upwards with w
    change HasFDerivAt
      (fun y : ℝ => posteriorVelocity κ c t (w.1, y))
      (posteriorVelocityObservationPartialSnd κ c t w) w.2
    exact hasFDerivAt_posteriorVelocity_observationSnd (κ := κ) hc ht w
  have hc₁ : ContinuousAt (↿f₁) z := by
    change ContinuousAt
      (fun w : ℝ × ℝ => posteriorVelocityObservationPartialFst κ c t w) z
    exact hfst
  have hc₂ : ContinuousAt (↿f₂) z := by
    change ContinuousAt
      (fun w : ℝ × ℝ => posteriorVelocityObservationPartialSnd κ c t w) z
    exact hsnd
  have hstrict := hasStrictFDerivAt_uncurry_coprod hd₁ hd₂ hc₁ hc₂
  change HasStrictFDerivAt (posteriorVelocity κ c t)
    ((↿f₁ z).coprod (↿f₂ z)) z at hstrict
  have hJacobian : (↿f₁ z).coprod (↿f₂ z) =
      posteriorVelocityObservationJacobian κ c t z := by
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    change posteriorVelocityObservationPartialFst κ c t z a +
        posteriorVelocityObservationPartialSnd κ c t z b =
      posteriorVelocityObservationJacobian κ c t z (a, b)
    simp [posteriorVelocityObservationJacobian]
  rw [hJacobian] at hstrict
  exact hstrict

/-- The same conditional interface in ordinary Fréchet form. -/
theorem hasFDerivAt_posteriorVelocity_of_observationPartialsContinuousAt
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ)
    (hfst : ContinuousAt (fun w : ℝ × ℝ => posteriorVelocityObservationPartialFst κ c t w) z)
    (hsnd : ContinuousAt (fun w : ℝ × ℝ => posteriorVelocityObservationPartialSnd κ c t w) z) :
    HasFDerivAt (posteriorVelocity κ c t)
      (posteriorVelocityObservationJacobian κ c t z) z :=
  (hasStrictFDerivAt_posteriorVelocity_of_observationPartialsContinuousAt
    hc ht z hfst hsnd).hasFDerivAt

/-- Once the two explicit partial-operator continuity obligations are met,
Mathlib's `fderiv` selection is exactly the assembled observation Jacobian at
the point.  This result is deliberately conditional for the same reason as
the preceding Fréchet derivative theorem. -/
theorem fderiv_posteriorVelocity_of_observationPartialsContinuousAt
    {κ c t : ℝ} (hc : 0 < c) (ht : t < 1) (z : ℝ × ℝ)
    (hfst : ContinuousAt (fun w : ℝ × ℝ => posteriorVelocityObservationPartialFst κ c t w) z)
    (hsnd : ContinuousAt (fun w : ℝ × ℝ => posteriorVelocityObservationPartialSnd κ c t w) z) :
    fderiv ℝ (posteriorVelocity κ c t) z = posteriorVelocityObservationJacobian κ c t z :=
  (hasFDerivAt_posteriorVelocity_of_observationPartialsContinuousAt
    hc ht z hfst hsnd).fderiv

end

end VPSP.RadialTwistPosteriorObservationJacobian

#print axioms
  VPSP.RadialTwistPosteriorObservationJacobian.hasDerivAt_posteriorVelocity_observationFst
#print axioms
  VPSP.RadialTwistPosteriorObservationJacobian.hasDerivAt_posteriorVelocity_observationSnd
#print axioms
  VPSP.RadialTwistPosteriorObservationJacobian.hasStrictFDerivAt_posteriorVelocity_of_observationPartialsContinuousAt
#print axioms
  VPSP.RadialTwistPosteriorObservationJacobian.hasFDerivAt_posteriorVelocity_of_observationPartialsContinuousAt
#print axioms
  VPSP.RadialTwistPosteriorObservationJacobian.fderiv_posteriorVelocity_of_observationPartialsContinuousAt
