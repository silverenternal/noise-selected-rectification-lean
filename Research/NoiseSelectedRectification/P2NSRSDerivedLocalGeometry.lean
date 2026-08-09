import Research.NoiseSelectedRectification.P2NSRSDerivedNormalScale
import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# F-derived local Taylor geometry for NSR-S

The NSR-S complexity cannot accept a reach or a remainder constant from a
caller.  This file makes the only permitted local inputs predicates of the
literal residual itself.  A certificate is a radius and a quadratic Taylor
bound for `F - target`; it is not an atlas cell, a summable sequence, or a
posterior datum.  The selected certificate is noncomputable, but every value
used by the radius and `G_q` definitions is recovered from that predicate.

The separate measurable-selection theorem remains an explicit N0 obligation:
classical choice alone does *not* prove measurability.  In particular this
module does not claim that a `sSup` boundary is itself a certified window.
-/

namespace VPSP.P2NSRSDerivedLocalGeometry

open Filter Asymptotics Topology
open Set
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSDerivedNormalScale

noncomputable section

/-- The exact second-order error of the literal residual at `x`. -/
def residualTaylorError
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x z : NSRSAmbient d) : NSRSAmbient m :=
  data.residual z - data.residual x - fderiv ℝ data.forward x (z - x)

/-- A local quadratic remainder certificate written solely in terms of the
literal residual and its actual derivative.  The cap `r ≤ 1` makes the
maximal-window envelope finite without changing local content. -/
def IsCertifiedTaylorWindow
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) (r K : ℝ) : Prop :=
  0 < r ∧ r ≤ 1 ∧ 0 ≤ K ∧
    ∀ z, z ∈ Metric.ball x r →
      ‖residualTaylorError data x z‖ ≤ K * ‖z - x‖ ^ 2

/-- The F-side local regularity condition needed to select a Taylor window.
It stores no radius or remainder field: it only asserts existence for the
definitions below. -/
def HasDerivedTaylorWindows
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : Prop :=
  ∀ x, ∃ r K, IsCertifiedTaylorWindow data x r K

/-- A countable, canonical subfamily of Taylor certificates.  Its radius and
remainder are fixed by the index, so a first-hit selection cannot hide a
user-supplied local constant. -/
def IsIntegerTaylorCertificate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) (n : ℕ) : Prop :=
  IsCertifiedTaylorWindow data x ((n + 1 : ℕ) : ℝ)⁻¹ (n + 1 : ℝ)

/-- The analytic `C²` local-remainder step must establish this existence
property.  It is still entirely a property of `forward` and `target`; no
chosen scale is stored in the NSR-S data. -/
def HasIntegerTaylorCertificates
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : Prop :=
  ∀ x, ∃ n, IsIntegerTaylorCertificate data x n

/-- Borelness of the literal countable Taylor-certificate layers.  This is
the exact analytic/descriptive-set-theoretic obligation left by the canonical
construction; it contains no selector as data. -/
def HasBorelIntegerTaylorLayers
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : Prop :=
  ∀ n, MeasurableSet {x | IsIntegerTaylorCertificate data x n}

/-- A `C²` literal forward map supplies an honest local quadratic Taylor
certificate at every point.  The proof follows the Banach-space
mean-value route already formalized in Mathlib: the first derivative is
locally Lipschitz (here through the pointwise Hölder API), and the
first-order Taylor error is therefore `O(‖z-x‖²)`.

This is deliberately an existence theorem only.  The canonical countable
construction below, rather than `Classical.choose`, is responsible for the
measurable global selection. -/
theorem exists_certifiedTaylorWindow_of_contDiff
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward)
    (x : NSRSAmbient d) :
    ∃ r K, IsCertifiedTaylorWindow data x r K := by
  let A := fderiv ℝ data.forward x
  let g : NSRSAmbient d → NSRSAmbient m :=
    fun w => data.forward w - data.forward x - A (w - x)
  have hbig : g =O[𝓝 x] (fun z => ‖z - x‖ ^ (2 : ℝ)) := by
    have hholder : ContDiffPointwiseHolderAt 1 (1 : unitInterval) data.forward x :=
      hC2.contDiffAt.contDiffPointwiseHolderAt (by norm_num) 1
    have hderivholder : ContDiffPointwiseHolderAt 0 (1 : unitInterval)
        (fderiv ℝ data.forward) x := hholder.fderiv (by omega)
    have hdiff : (fun z => fderiv ℝ data.forward z - A) =O[𝓝 x]
        (fun z => ‖z - x‖ ^ (1 : ℝ)) := by
      simpa [A] using (ContDiffPointwiseHolderAt.zero_order_iff.mp hderivholder).2
    have hgderiv : (fun z => fderiv ℝ g z) = fun z => fderiv ℝ data.forward z - A := by
      funext z
      have hF : DifferentiableAt ℝ data.forward z := hC2.differentiable (by norm_num) z
      have hh : DifferentiableAt ℝ (fun w => data.forward w - data.forward x) z := hF.sub_const _
      have hqeq : (fun w => A (w - x)) = fun w => A w - A x := by
        funext w
        exact A.map_sub w x
      have hq : DifferentiableAt ℝ (fun w => A (w - x)) z := by
        rw [hqeq]
        exact A.differentiableAt.sub_const _
      change fderiv ℝ ((fun w => data.forward w - data.forward x) - fun w => A (w - x)) z = _
      rw [fderiv_sub hh hq, fderiv_sub_const, hqeq, fderiv_sub_const]
      rw [A.hasFDerivAt.fderiv]
    have hgg : (fun z => fderiv ℝ g z) =O[𝓝 x] (fun z => ‖z - x‖ ^ (1 : ℝ)) := by
      rw [hgderiv]
      exact hdiff
    have hgdiff : Differentiable ℝ g := by
      intro z
      have hh : DifferentiableAt ℝ (fun w => data.forward w - data.forward x) z :=
        (hC2.differentiable (by norm_num) z).sub_const _
      have hqeq : (fun w => A (w - x)) = fun w => A w - A x := by
        funext w
        exact A.map_sub w x
      have hq : DifferentiableAt ℝ (fun w => A (w - x)) z := by
        rw [hqeq]
        exact A.differentiableAt.sub_const _
      exact hh.sub hq
    have hzero : g x = 0 := by
      dsimp [g]
      simp
    have htwo := isBigO_norm_rpow_add_one_of_fderiv_of_apply_eq_zero (a := x) (f := g)
      (r := (1 : ℝ)) (by norm_num) (Filter.Eventually.of_forall hgdiff) hgg hzero
    have hpow : (fun z : NSRSAmbient d => ‖z - x‖ ^ ((1 : ℝ) + 1)) =
        (fun z => ‖z - x‖ ^ (2 : ℝ)) := by
      funext z
      norm_num
    rwa [hpow] at htwo
  obtain ⟨K, hKpos, hK⟩ := hbig.exists_pos
  rw [Asymptotics.IsBigOWith_def] at hK
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hK
  refine ⟨min r 1, K, lt_min hrpos zero_lt_one, min_le_right _ _, hKpos.le, ?_⟩
  intro z hz
  have hzbig : z ∈ Metric.ball x r := Metric.mem_ball.mpr (lt_of_lt_of_le hz (min_le_left _ _))
  have hzg := hr z hzbig
  have hres : residualTaylorError data x z = g z := by
    dsimp [residualTaylorError, NSRSFibreSkeleton.residual, g]
    abel
  rw [hres]
  simpa [Real.norm_rpow_of_nonneg (norm_nonneg _)] using hzg

/-- The unquantized F-side existence property is a direct consequence of
`C²` regularity; no atlas or externally chosen Taylor data is introduced. -/
theorem hasDerivedTaylorWindows_of_contDiff
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    HasDerivedTaylorWindows data :=
  fun x => exists_certifiedTaylorWindow_of_contDiff data hC2 x

/-- Round a genuine local Taylor certificate to the fixed countable grid.
The radius is rounded downward and the remainder upward, so the certificate
remains a literal consequence of `F`; the countable grid adds no regularity
assumption. -/
theorem hasIntegerTaylorCertificates_of_hasDerivedTaylorWindows
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hlocal : HasDerivedTaylorWindows data) :
    HasIntegerTaylorCertificates data := by
  intro x
  rcases hlocal x with ⟨r, K, hr, hrone, hK, hbound⟩
  obtain ⟨nr, hnr⟩ := exists_nat_one_div_lt hr
  obtain ⟨nK, hnK⟩ := exists_nat_gt K
  let n := max nr nK
  refine ⟨n, ?_⟩
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by norm_num]
    exact inv_le_one_of_one_le₀ (by linarith)
  · intro z hz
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
    have hz_r : z ∈ Metric.ball x r := Metric.mem_ball.mpr (lt_of_lt_of_le hz hrad_lt.le)
    have hK_le : K ≤ (n + 1 : ℝ) := by
      have : K < (nK : ℝ) := hnK
      exact this.le.trans (by exact_mod_cast Nat.le_succ_of_le hn_K)
    calc
      ‖residualTaylorError data x z‖ ≤ K * ‖z - x‖ ^ 2 := hbound z hz_r
      _ ≤ (n + 1 : ℝ) * ‖z - x‖ ^ 2 := by gcongr

/-- `C²` regularity implies availability of the canonical countable Taylor
certificate family used by the NSR-S measurable selector. -/
theorem hasIntegerTaylorCertificates_of_contDiff
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hC2 : ContDiff ℝ 2 data.forward) :
    HasIntegerTaylorCertificates data :=
  hasIntegerTaylorCertificates_of_hasDerivedTaylorWindows data
    (hasDerivedTaylorWindows_of_contDiff data hC2)

/-- Least valid integer Taylor certificate.  This is the canonical
replacement for a `Classical.choose` pair in the eventual global `G_q`
path. -/
noncomputable def canonicalTaylorCertificateIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasIntegerTaylorCertificates data)
    (x : NSRSAmbient d) : ℕ :=
  by
    classical
    exact Nat.find (hgrid x)

def canonicalTaylorWindow
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasIntegerTaylorCertificates data)
    (x : NSRSAmbient d) : ℝ :=
  ((canonicalTaylorCertificateIndex data hgrid x + 1 : ℕ) : ℝ)⁻¹

def canonicalTaylorRemainder
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasIntegerTaylorCertificates data)
    (x : NSRSAmbient d) : ℝ :=
  canonicalTaylorCertificateIndex data hgrid x + 1

theorem canonicalTaylorCertificate_spec
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasIntegerTaylorCertificates data)
    (x : NSRSAmbient d) :
    IsCertifiedTaylorWindow data x
      (canonicalTaylorWindow data hgrid x) (canonicalTaylorRemainder data hgrid x) := by
  classical
  exact Nat.find_spec (hgrid x)

theorem canonicalTaylorWindow_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasIntegerTaylorCertificates data)
    (x : NSRSAmbient d) : 0 < canonicalTaylorWindow data hgrid x := by
  unfold canonicalTaylorWindow
  positivity

/-- Once its literal certificate layers are Borel, the least-index selector
is Borel by Mathlib's countable `Nat.find` construction.  This is a genuine
first-hit measurable map, not a measurable-selection axiom. -/
theorem measurable_canonicalTaylorCertificateIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasIntegerTaylorCertificates data)
    (hlayers : HasBorelIntegerTaylorLayers data) :
    Measurable (canonicalTaylorCertificateIndex data hgrid) := by
  classical
  change Measurable (fun x => Nat.find (hgrid x))
  exact measurable_find (p := fun x n => IsIntegerTaylorCertificate data x n) hgrid hlayers

/-- The canonical radius inherits Borel measurability from its first-hit
index. -/
theorem measurable_canonicalTaylorWindow
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasIntegerTaylorCertificates data)
    (hlayers : HasBorelIntegerTaylorLayers data) :
    Measurable (canonicalTaylorWindow data hgrid) := by
  let radius_of_index : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hradius : Measurable radius_of_index := measurable_of_countable radius_of_index
  exact hradius.comp (measurable_canonicalTaylorCertificateIndex data hgrid hlayers)

/-- The canonical Taylor remainder is likewise Borel once the certificate
layers have been proved Borel. -/
theorem measurable_canonicalTaylorRemainder
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hgrid : HasIntegerTaylorCertificates data)
    (hlayers : HasBorelIntegerTaylorLayers data) :
    Measurable (canonicalTaylorRemainder data hgrid) := by
  let remainder_of_index : ℕ → ℝ := fun n => n + 1
  have hremainder : Measurable remainder_of_index := measurable_of_countable remainder_of_index
  exact hremainder.comp (measurable_canonicalTaylorCertificateIndex data hgrid hlayers)

/-- The canonical first-hit `G_q` integrand.  The outstanding Borel-layer
proof concerns this named construction, not an arbitrary chosen witness. -/
def canonicalDerivedIntrinsicGqIntegrand
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hgrid : HasIntegerTaylorCertificates data)
    (x : NSRSAmbient d) : ℝ :=
  let sigma := derivedNormalLowerScale data x
  let K := canonicalTaylorRemainder data hgrid x
  let radius := NSRSFibreSkeleton.usableRadiusFrom (canonicalTaylorWindow data hgrid x) sigma K
  data.gaussianWeight x / data.normalGram x *
    (1 + radius⁻¹ ^ q + ((K + 1) / sigma) ^ q + ((K + 1) / sigma ^ 2) ^ q)

/-- The set of all literal-residual Taylor-window radii at `x`. -/
def certifiedTaylorWindowSet
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) : Set ℝ :=
  {r | ∃ K, IsCertifiedTaylorWindow data x r K}

/-- The maximal *envelope* of certified radii.  It is a derived F-side
quantity; no assertion is made that the endpoint itself is a certificate. -/
def maximalCertifiedWindow
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) : ℝ :=
  sSup (certifiedTaylorWindowSet data x)

/-- A selected certificate is obtained only from the F-side existential
property.  This is not a user-supplied radius/remainder parameter. -/
noncomputable def selectedTaylorCertificate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) : {p : ℝ × ℝ // IsCertifiedTaylorWindow data x p.1 p.2} :=
  ⟨(Classical.choose (hwindows x),
      Classical.choose (Classical.choose_spec (hwindows x))),
    Classical.choose_spec (Classical.choose_spec (hwindows x))⟩

def derivedLocalWindow
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) : ℝ :=
  (selectedTaylorCertificate data hwindows x).1.1

def derivedLocalRemainder
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) : ℝ :=
  (selectedTaylorCertificate data hwindows x).1.2

theorem selectedTaylorCertificate_spec
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) :
    IsCertifiedTaylorWindow data x
      (derivedLocalWindow data hwindows x) (derivedLocalRemainder data hwindows x) :=
  (selectedTaylorCertificate data hwindows x).2

theorem derivedLocalWindow_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) : 0 < derivedLocalWindow data hwindows x :=
  (selectedTaylorCertificate_spec data hwindows x).1

theorem derivedLocalRemainder_nonneg
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) : 0 ≤ derivedLocalRemainder data hwindows x :=
  (selectedTaylorCertificate_spec data hwindows x).2.2.1

theorem derivedLocalWindow_mem_certifiedTaylorWindowSet
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) :
    derivedLocalWindow data hwindows x ∈ certifiedTaylorWindowSet data x :=
  ⟨derivedLocalRemainder data hwindows x, selectedTaylorCertificate_spec data hwindows x⟩

theorem maximalCertifiedWindow_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) : 0 < maximalCertifiedWindow data x := by
  let S := certifiedTaylorWindowSet data x
  have hnonempty : S.Nonempty :=
    ⟨derivedLocalWindow data hwindows x,
      derivedLocalWindow_mem_certifiedTaylorWindowSet data hwindows x⟩
  have hbounded : BddAbove S := by
    refine ⟨1, ?_⟩
    intro r hr
    rcases hr with ⟨K, hcert⟩
    exact hcert.2.1
  have hle : derivedLocalWindow data hwindows x ≤ sSup S := by
    exact le_csSup hbounded (derivedLocalWindow_mem_certifiedTaylorWindowSet data hwindows x)
  exact lt_of_lt_of_le (derivedLocalWindow_pos data hwindows x) hle

/-- The only admissible usable window: the local F-derived Taylor window,
the actual maximal envelope, and the derivative-derived normal lower scale
are combined with the fixed radius convention. -/
def derivedUsableRadius
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) : ℝ :=
  NSRSFibreSkeleton.usableRadiusFrom
    (min (derivedLocalWindow data hwindows x) (maximalCertifiedWindow data x))
    (derivedNormalLowerScale data x)
    (derivedLocalRemainder data hwindows x)

/-- The corrected F-derived pointwise NSR-S complexity integrand.  `J` is
the normal Gram factor, whereas the Taylor penalties use the least-normal
lower scale; these are distinct geometric quantities. -/
def derivedIntrinsicGqIntegrand
    {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data)
    (x : NSRSAmbient d) : ℝ :=
  let sigma := derivedNormalLowerScale data x
  let K := derivedLocalRemainder data hwindows x
  let radius := derivedUsableRadius data hwindows x
  data.gaussianWeight x / data.normalGram x *
    (1 + radius⁻¹ ^ q + ((K + 1) / sigma) ^ q + ((K + 1) / sigma ^ 2) ^ q)

/-- Explicitly separate the remaining measurable-selection obligation from
the F-derived definitions.  This predicate has no externally supplied
scale/window/remainder fields. -/
def HasMeasurableDerivedLocalGeometry
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hwindows : HasDerivedTaylorWindows data) : Prop :=
  Measurable (derivedNormalLowerScale data) ∧
    Measurable (derivedLocalWindow data hwindows) ∧
    Measurable (derivedLocalRemainder data hwindows) ∧
    Measurable (derivedUsableRadius data hwindows)

end

end VPSP.P2NSRSDerivedLocalGeometry

#print axioms VPSP.P2NSRSDerivedLocalGeometry.derivedLocalWindow_pos
#print axioms VPSP.P2NSRSDerivedLocalGeometry.maximalCertifiedWindow_pos
#print axioms VPSP.P2NSRSDerivedLocalGeometry.measurable_canonicalTaylorCertificateIndex
#print axioms VPSP.P2NSRSDerivedLocalGeometry.measurable_canonicalTaylorWindow
