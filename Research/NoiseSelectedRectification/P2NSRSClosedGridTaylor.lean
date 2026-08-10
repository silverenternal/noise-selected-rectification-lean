import Research.NoiseSelectedRectification.P2NSRSDerivedLocalGeometry
import Research.NoiseSelectedRectification.P2NSRSPivotNormalScale

/-!
# Closed-grid Taylor certificates for NSR-S

The canonical selector must be measurably defined.  A strict-ball universal
condition is inconvenient for that purpose, so this module introduces the
stronger closed-ball condition after a fixed affine rescaling to the compact
unit ball.  The first theorem proves the only direction needed by the live
NSR-S path: a closed-grid certificate yields the existing strict-grid
certificate.  The following node will prove that each fixed-index closed
layer is Borel from `C²` continuity; this file deliberately does not assume
that conclusion.
-/

namespace VPSP.P2NSRSClosedGridTaylor

open Filter Set Asymptotics Topology
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSDerivedLocalGeometry
open VPSP.P2NSRSDerivedNormalScale
open VPSP.P2NSRSPivotNormalScale

noncomputable section

/-- A closed version of an integer-grid Taylor certificate.  Its quantifier
ranges over one fixed compact unit ball after the affine rescaling
`z = x + r u`.  It contains no chosen atlas, posterior, or external local
constant. -/
def IsClosedIntegerTaylorCertificate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) (n : ℕ) : Prop :=
  ∀ u, u ∈ Metric.closedBall 0 1 →
    ‖residualTaylorError data x
      (x + (((n + 1 : ℕ) : ℝ)⁻¹) • u)‖ ≤
      (n + 1 : ℝ) * ‖(((n + 1 : ℕ) : ℝ)⁻¹) • u‖ ^ 2

/-- Pointwise availability of the stronger closed-grid certificates. -/
def HasClosedIntegerTaylorCertificates
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : Prop :=
  ∀ x, ∃ n, IsClosedIntegerTaylorCertificate data x n

/-- Fixed closed-grid layers are closed, hence Borel, when the literal
forward map and its Fréchet derivative are continuous.  This avoids a
projection/measurable-selection shortcut: after rescaling, the defining
universal inequality is an arbitrary intersection of closed pointwise
inequalities. -/
theorem isClosed_closedIntegerTaylorCertificateLayer
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hforward : Continuous data.forward)
    (hderiv : Continuous (fderiv ℝ data.forward)) (n : ℕ) :
    IsClosed {x | IsClosedIntegerTaylorCertificate data x n} := by
  let r : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  rw [show {x | IsClosedIntegerTaylorCertificate data x n} =
    ⋂ u, ⋂ _ : u ∈ Metric.closedBall (0 : NSRSAmbient d) 1,
      {x | ‖residualTaylorError data x (x + r • u)‖ ≤
        (n + 1 : ℝ) * ‖r • u‖ ^ 2} by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      change (∀ u, u ∈ Metric.closedBall 0 1 →
        ‖residualTaylorError data x (x + (((n + 1 : ℕ) : ℝ)⁻¹) • u)‖ ≤
          (n + 1 : ℝ) * ‖(((n + 1 : ℕ) : ℝ)⁻¹) • u‖ ^ 2) ↔ _
      simp [r]]
  refine isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  have hshift : Continuous (fun x : NSRSAmbient d => x + r • u) :=
    continuous_id.add continuous_const
  have hleft : Continuous (fun x : NSRSAmbient d =>
      ‖data.forward (x + r • u) - data.forward x -
        fderiv ℝ data.forward x (r • u)‖) :=
    (((hforward.comp hshift).sub hforward).sub (hderiv.clm_apply continuous_const)).norm
  have hclosed := isClosed_le hleft (continuous_const : Continuous fun _ : NSRSAmbient d =>
    (n + 1 : ℝ) * ‖r • u‖ ^ 2)
  simpa [residualTaylorError, NSRSFibreSkeleton.residual] using hclosed

/-- `C²` continuity is enough for the preceding closed-layer theorem. -/
theorem isClosed_closedIntegerTaylorCertificateLayer_of_contDiff
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) (n : ℕ) :
    IsClosed {x | IsClosedIntegerTaylorCertificate data x n} :=
  isClosed_closedIntegerTaylorCertificateLayer data hC2.continuous
    (hC2.continuous_fderiv (by norm_num)) n

/-- A local strict-ball certificate can be rounded to a closed-grid
certificate.  Closed-grid availability therefore follows from the already
formalized `C²` local Taylor theorem without strengthening the F-side class. -/
theorem hasClosedIntegerTaylorCertificates_of_hasDerivedTaylorWindows
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hlocal : HasDerivedTaylorWindows data) :
    HasClosedIntegerTaylorCertificates data := by
  intro x
  rcases hlocal x with ⟨r, K, hr, _hrone, _hK, hbound⟩
  obtain ⟨nr, hnr⟩ := exists_nat_one_div_lt hr
  obtain ⟨nK, hnK⟩ := exists_nat_gt K
  let n := max nr nK
  refine ⟨n, ?_⟩
  intro u hu
  have hn_nr : nr ≤ n := le_max_left _ _
  have hn_K : nK ≤ n := le_max_right _ _
  have hrad_le : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((nr + 1 : ℕ) : ℝ)⁻¹ := by
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num,
      show ((nr + 1 : ℕ) : ℝ) = (nr : ℝ) + 1 by norm_num,
      inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn_nr)
  have hrad_lt : ((n + 1 : ℕ) : ℝ)⁻¹ < r := by
    calc
      ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((nr + 1 : ℕ) : ℝ)⁻¹ := hrad_le
      _ = 1 / (nr + 1 : ℝ) := by norm_num
      _ < r := hnr
  have hu_norm : ‖u‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hz_r : x + (((n + 1 : ℕ) : ℝ)⁻¹) • u ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖x + (((n + 1 : ℕ) : ℝ)⁻¹) • u - x‖ = ‖(((n + 1 : ℕ) : ℝ)⁻¹) • u‖ := by
        abel_nf
      _ = |((n + 1 : ℕ) : ℝ)⁻¹| * ‖u‖ := norm_smul _ _
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [show 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ by positivity]
      _ < r := hrad_lt
  have hK_le : K ≤ (n + 1 : ℝ) := by
    have : K < (nK : ℝ) := hnK
    exact this.le.trans (by exact_mod_cast Nat.le_succ_of_le hn_K)
  calc
    ‖residualTaylorError data x (x + (((n + 1 : ℕ) : ℝ)⁻¹) • u)‖ ≤
        K * ‖x + (((n + 1 : ℕ) : ℝ)⁻¹) • u - x‖ ^ 2 := hbound _ hz_r
    _ = K * ‖(((n + 1 : ℕ) : ℝ)⁻¹) • u‖ ^ 2 := by
      congr 2
      abel_nf
    _ ≤ (n + 1 : ℝ) * ‖(((n + 1 : ℕ) : ℝ)⁻¹) • u‖ ^ 2 := by gcongr

/-- The stronger closed-grid certificates are available from the literal
`C²` forward map. -/
theorem hasClosedIntegerTaylorCertificates_of_contDiff
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    HasClosedIntegerTaylorCertificates data :=
  hasClosedIntegerTaylorCertificates_of_hasDerivedTaylorWindows data
    (hasDerivedTaylorWindows_of_contDiff data hC2)

/-- Borelness of all fixed closed-grid certificate layers. -/
theorem hasBorelClosedIntegerTaylorCertificateLayers_of_contDiff
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    ∀ n, MeasurableSet {x | IsClosedIntegerTaylorCertificate data x n} :=
  fun n => (isClosed_closedIntegerTaylorCertificateLayer_of_contDiff data hC2 n).measurableSet

/-- The closed compact certificate is a conservative strengthening of the
strict-ball certificate already consumed by the canonical NSR-S integrand.
The proof performs the scale conversion explicitly; no "closed implies open"
step is hidden behind a choice. -/
theorem isIntegerTaylorCertificate_of_closed
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) (n : ℕ)
    (hclosed : IsClosedIntegerTaylorCertificate data x n) :
    IsIntegerTaylorCertificate data x n := by
  let r : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hrpos : 0 < r := by
    dsimp [r]
    positivity
  have hrne : r ≠ 0 := ne_of_gt hrpos
  refine ⟨hrpos, ?_, by positivity, ?_⟩
  · rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num]
    exact inv_le_one_of_one_le₀ (by linarith)
  · intro z hz
    let u : NSRSAmbient d := r⁻¹ • (z - x)
    have hu : u ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖u‖ = ‖r⁻¹‖ * ‖z - x‖ := by rw [norm_smul]
        _ = r⁻¹ * ‖z - x‖ := by rw [Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le)]
        _ ≤ r⁻¹ * r := by gcongr; exact hz.le
        _ = 1 := inv_mul_cancel₀ hrne
    have h := hclosed u hu
    have hrec : x + r • u = z := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hrne, one_smul]
      abel
    have hnorm : ‖r • u‖ = ‖z - x‖ := by
      rw [show r • u = z - x by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hrne, one_smul]]
    change ‖residualTaylorError data x (x + r • u)‖ ≤
      (n + 1 : ℝ) * ‖r • u‖ ^ 2 at h
    rw [hrec, hnorm] at h
    exact h

/-- Least valid closed-grid Taylor certificate.  Unlike the older strict-ball
selector, this one has its Borel layers derived from `C²` in the same module. -/
noncomputable def canonicalClosedTaylorCertificateIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) : ℕ := by
  classical
  exact Nat.find (hgrid x)

def canonicalClosedTaylorWindow
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) : ℝ :=
  ((canonicalClosedTaylorCertificateIndex data hgrid x + 1 : ℕ) : ℝ)⁻¹

def canonicalClosedTaylorRemainder
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) : ℝ :=
  canonicalClosedTaylorCertificateIndex data hgrid x + 1

/-- The selected grid radius is strictly positive; this is a fact about the
actual least natural certificate, not an externally imposed radius bound. -/
theorem canonicalClosedTaylorWindow_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) :
    0 < canonicalClosedTaylorWindow data hgrid x := by
  unfold canonicalClosedTaylorWindow
  positivity

/-- The selected integer remainder is finite and at least one. -/
theorem one_le_canonicalClosedTaylorRemainder
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) :
    1 ≤ canonicalClosedTaylorRemainder data hgrid x := by
  unfold canonicalClosedTaylorRemainder
  have hnonneg : 0 ≤ (canonicalClosedTaylorCertificateIndex data hgrid x : ℝ) :=
    Nat.cast_nonneg _
  linarith

theorem canonicalClosedTaylorRemainder_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) :
    0 < canonicalClosedTaylorRemainder data hgrid x :=
  lt_of_lt_of_le zero_lt_one (one_le_canonicalClosedTaylorRemainder data hgrid x)

theorem canonicalClosedTaylorCertificate_spec
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) :
    IsClosedIntegerTaylorCertificate data x
      (canonicalClosedTaylorCertificateIndex data hgrid x) := by
  classical
  exact Nat.find_spec (hgrid x)

/-- Any explicit closed-grid Taylor certificate bounds the canonical least
certificate from above.  This is the bridge from a concrete witness estimate
to the promoted measurable selector: later positive instances need not alter
the selector or introduce a parallel radius. -/
theorem canonicalClosedTaylorCertificateIndex_le_of_certificate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) (n : ℕ) (hn : IsClosedIntegerTaylorCertificate data x n) :
    canonicalClosedTaylorCertificateIndex data hgrid x ≤ n := by
  classical
  exact Nat.find_min' (hgrid x) hn

/-- A concrete closed-grid certificate gives an upper bound for the live
Taylor remainder.  Its proof uses the least-certificate theorem above, so it
does not replace the canonical selector by a hand-picked local constant. -/
theorem canonicalClosedTaylorRemainder_le_of_certificate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) (n : ℕ) (hn : IsClosedIntegerTaylorCertificate data x n) :
    canonicalClosedTaylorRemainder data hgrid x ≤ n + 1 := by
  unfold canonicalClosedTaylorRemainder
  have hle := canonicalClosedTaylorCertificateIndex_le_of_certificate data hgrid x n hn
  have hcast : (canonicalClosedTaylorCertificateIndex data hgrid x : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hle
  norm_num
  linarith

/-- The same explicit certificate gives a lower bound for the live canonical
window.  This is the direction needed for negative powers in the promoted
`G_q`: a witness controls the actual least selector rather than merely proving
that some untracked window exists. -/
theorem canonicalClosedTaylorWindow_least_lower_bound_of_certificate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) (n : ℕ) (hn : IsClosedIntegerTaylorCertificate data x n) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ canonicalClosedTaylorWindow data hgrid x := by
  unfold canonicalClosedTaylorWindow
  have hle := canonicalClosedTaylorCertificateIndex_le_of_certificate data hgrid x n hn
  rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num,
    show ((canonicalClosedTaylorCertificateIndex data hgrid x + 1 : ℕ) : ℝ) =
      (canonicalClosedTaylorCertificateIndex data hgrid x : ℝ) + 1 by norm_num,
    inv_eq_one_div, inv_eq_one_div]
  apply one_div_le_one_div_of_le
  · positivity
  · have hcast : (canonicalClosedTaylorCertificateIndex data hgrid x : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hle
    linarith

theorem canonicalClosedTaylorCertificate_isInteger
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasClosedIntegerTaylorCertificates data)
    (x : NSRSAmbient d) :
    IsIntegerTaylorCertificate data x
      (canonicalClosedTaylorCertificateIndex data hgrid x) :=
  isIntegerTaylorCertificate_of_closed data x _
    (canonicalClosedTaylorCertificate_spec data hgrid x)

theorem measurable_canonicalClosedTaylorCertificateIndex_of_contDiff
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    Measurable (canonicalClosedTaylorCertificateIndex data
      (hasClosedIntegerTaylorCertificates_of_contDiff data hC2)) := by
  classical
  change Measurable (fun x => Nat.find (hasClosedIntegerTaylorCertificates_of_contDiff data hC2 x))
  exact measurable_find (p := fun x n => IsClosedIntegerTaylorCertificate data x n)
    (hasClosedIntegerTaylorCertificates_of_contDiff data hC2)
    (hasBorelClosedIntegerTaylorCertificateLayers_of_contDiff data hC2)

theorem measurable_canonicalClosedTaylorWindow_of_contDiff
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    Measurable (canonicalClosedTaylorWindow data
      (hasClosedIntegerTaylorCertificates_of_contDiff data hC2)) := by
  let radius_of_index : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  exact (measurable_of_countable radius_of_index).comp
    (measurable_canonicalClosedTaylorCertificateIndex_of_contDiff data hC2)

theorem measurable_canonicalClosedTaylorRemainder_of_contDiff
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    Measurable (canonicalClosedTaylorRemainder data
      (hasClosedIntegerTaylorCertificates_of_contDiff data hC2)) := by
  let remainder_of_index : ℕ → ℝ := fun n => n + 1
  exact (measurable_of_countable remainder_of_index).comp
    (measurable_canonicalClosedTaylorCertificateIndex_of_contDiff data hC2)

/-- The single usable radius on the promoted NSR-S route.  It combines only
the least closed-grid Taylor window, the Borel finite-pivot Cramer scale, and
the least closed-grid remainder. -/
def closedGridDerivedUsableRadius
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) : ℝ :=
  let hgrid := hasClosedIntegerTaylorCertificates_of_contDiff data hC2
  NSRSFibreSkeleton.usableRadiusFrom
    (canonicalClosedTaylorWindow data hgrid x)
    (gluedPivotDerivativeCramerScale data.forward x)
    (canonicalClosedTaylorRemainder data hgrid x)

theorem closedGridDerivedUsableRadius_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) :
    0 < closedGridDerivedUsableRadius data hC2 x := by
  unfold closedGridDerivedUsableRadius
  dsimp
  apply NSRSFibreSkeleton.usableRadiusFrom_pos
  · exact canonicalClosedTaylorWindow_pos data _ x
  · exact gluedPivotDerivativeCramerScale_pos data.forward x
  · exact (canonicalClosedTaylorRemainder_pos data _ x).le

theorem measurable_closedGridDerivedUsableRadius
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    Measurable (closedGridDerivedUsableRadius data hC2) := by
  unfold closedGridDerivedUsableRadius
  dsimp
  exact (measurable_canonicalClosedTaylorWindow_of_contDiff data hC2).min
    ((measurable_gluedPivotDerivativeCramerScale data.forward hC2).div
      (measurable_const.mul
        ((measurable_canonicalClosedTaylorRemainder_of_contDiff data hC2).add
          measurable_const)))

/-- The promoted NSR-S `G_q` pointwise integrand.  Its Taylor radius and
remainder are the measurable least closed-grid certificate derived from the
literal `C²` map; its normal scale is the Borel finite-pivot Cramer scale,
not the older choice-dependent inverse-equivalence expression.  This is the
live replacement for the legacy call-site integrand that accepted reach and
remainder arguments. -/
def closedGridDerivedIntrinsicGqIntegrand
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) : ℝ :=
  let hgrid := hasClosedIntegerTaylorCertificates_of_contDiff data hC2
  let sigma := gluedPivotDerivativeCramerScale data.forward x
  let K := canonicalClosedTaylorRemainder data hgrid x
  let radius := closedGridDerivedUsableRadius data hC2 x
  data.gaussianWeight x / data.normalGram x *
    (1 + radius⁻¹ ^ q + ((K + 1) / sigma) ^ q + ((K + 1) / sigma ^ 2) ^ q)

/-- The literal Gaussian prior factor is Borel.  Keeping this elementary fact
named prevents the N2 integrable-envelope step from silently treating the
prior density as an external measurable weight. -/
theorem continuous_gaussianWeight
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    Continuous data.gaussianWeight := by
  unfold NSRSFibreSkeleton.gaussianWeight
  fun_prop

/-- The literal Gaussian prior factor is Borel.  Keeping this elementary fact
named prevents the N2 integrable-envelope step from silently treating the
prior density as an external measurable weight. -/
theorem measurable_gaussianWeight
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    Measurable data.gaussianWeight := by
  exact (continuous_gaussianWeight data).measurable

/-- The promoted closed-grid Cramer integrand is a genuine Borel scalar
field.  In particular, its `normalGram` denominator is no longer merely a
pointwise geometric definition: `P2NSRSPivotNormalScale` supplies its finite
Borel determinant representation.  This proves measurability only; N2 must
still establish the single intrinsic integrability bound. -/
theorem measurable_closedGridDerivedIntrinsicGqIntegrand
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    Measurable (closedGridDerivedIntrinsicGqIntegrand q data hC2) := by
  let hgrid := hasClosedIntegerTaylorCertificates_of_contDiff data hC2
  let sigma : NSRSAmbient d → ℝ := gluedPivotDerivativeCramerScale data.forward
  let K : NSRSAmbient d → ℝ := canonicalClosedTaylorRemainder data hgrid
  let radius : NSRSAmbient d → ℝ := closedGridDerivedUsableRadius data hC2
  have hsigma : Measurable sigma :=
    measurable_gluedPivotDerivativeCramerScale data.forward hC2
  have hK : Measurable K :=
    measurable_canonicalClosedTaylorRemainder_of_contDiff data hC2
  have hradius : Measurable radius := measurable_closedGridDerivedUsableRadius data hC2
  have hgram : Measurable data.normalGram := by
    unfold NSRSFibreSkeleton.normalGram
    exact measurable_normalGramFactor_rankSelectedNormalRestriction data.forward hC2
  change Measurable (fun x => data.gaussianWeight x / data.normalGram x *
    (1 + (radius x)⁻¹ ^ q + ((K x + 1) / sigma x) ^ q +
      ((K x + 1) / sigma x ^ 2) ^ q))
  have hinterior : Measurable (fun x =>
      1 + (radius x)⁻¹ ^ q + ((K x + 1) / sigma x) ^ q +
        ((K x + 1) / sigma x ^ 2) ^ q) := by
    exact (((measurable_const.add (hradius.inv.pow_const q)).add
      (((hK.add measurable_const).div hsigma).pow_const q)).add
        (((hK.add measurable_const).div (hsigma.pow_const 2)).pow_const q))
  exact ((measurable_gaussianWeight data).div hgram).mul hinterior

end

end VPSP.P2NSRSClosedGridTaylor

#print axioms VPSP.P2NSRSClosedGridTaylor.isIntegerTaylorCertificate_of_closed
#print axioms VPSP.P2NSRSClosedGridTaylor.canonicalClosedTaylorCertificateIndex_le_of_certificate
#print axioms VPSP.P2NSRSClosedGridTaylor.canonicalClosedTaylorRemainder_le_of_certificate
#print axioms VPSP.P2NSRSClosedGridTaylor.canonicalClosedTaylorWindow_least_lower_bound_of_certificate
#print axioms VPSP.P2NSRSClosedGridTaylor.continuous_gaussianWeight
#print axioms VPSP.P2NSRSClosedGridTaylor.measurable_gaussianWeight
#print axioms VPSP.P2NSRSClosedGridTaylor.measurable_closedGridDerivedIntrinsicGqIntegrand
