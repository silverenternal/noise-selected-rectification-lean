import Research.NoiseSelectedRectification.P2NSRSDerivedNormalScale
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
