import Research.NoiseSelectedRectification.P2StrictProfileTubeGeometry
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Countability from literal separated physical root tubes

This is the first noncompact assembly lemma for the profile calibration. It
does not add an enumeration, a summability field, or a posterior conclusion to
the profile structure. Instead it derives countability of the literal root
set from two F-side consequences already proved in the strict tube module:
one common positive radius and pairwise disjoint, nonempty open root tubes in
the separable ambient plane.

The next P2-G2 step is quantitative: derive a Gaussian weighted packing bound
from the separation. Countability alone is deliberately not presented as that
stronger result.
-/

namespace VPSP.P2ProfileRootCountability

open MeasureTheory Set
open VPSP.P1UniformlySeparatedCleanFibreClass
open VPSP.P1UniformlySeparatedCleanFibreClass.UniformlySeparatedSimpleRootProfile
open VPSP.P2StrictProfileTubeGeometry

noncomputable section

/-- Literal root tubes are open. Together with their nonempty physical
centres, this lets separability of `R x R` derive root countability without an
extra atlas-index assumption. -/
theorem isOpen_strictProfileRootTube (r rho : ℝ) :
    IsOpen (strictProfileRootTube r rho) := by
  unfold strictProfileRootTube
  exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)

/-- A positive-radius literal root tube contains its physical centre. -/
theorem strictProfileRootTube_nonempty {r rho : ℝ} (hrho : 0 < rho) :
    (strictProfileRootTube r rho).Nonempty := by
  refine ⟨(r, 1), ?_⟩
  constructor <;> simpa using hrho

/-- Uniformly separated roots form a countable set, derived through their
literal pairwise-disjoint physical tubes. The proof uses no selected
enumeration and no posterior measure. -/
theorem root_set_countable (profile : UniformlySeparatedSimpleRootProfile) :
    profile.roots.Countable := by
  rcases exists_strictProfileTube_radius profile with
    ⟨rho, hrho, _hrho_quarter, _hsheet, hroot⟩
  have hdisjoint : Pairwise fun r s : profile.roots =>
      Disjoint (strictProfileRootTube (r : ℝ) rho) (strictProfileRootTube (s : ℝ) rho) := by
    intro r s hrs
    have hcoe_ne : (r : ℝ) ≠ (s : ℝ) := fun h => hrs (Subtype.ext h)
    exact hroot r.property s.property hcoe_ne
  have hcountable : Countable profile.roots :=
    hdisjoint.countable_of_isOpen_disjoint
      (fun r => isOpen_strictProfileRootTube (r : ℝ) rho)
      (fun r => strictProfileRootTube_nonempty hrho)
  exact hcountable

/-- The F-side separation also makes the literal root set closed.  This is a
geometric statement about the roots themselves, separate from posterior
tightness. -/
theorem isClosed_root_set (profile : UniformlySeparatedSimpleRootProfile) :
    IsClosed profile.roots := by
  rcases profile.exists_root_separation with ⟨separation, hseparation, hroots⟩
  apply Metric.isClosed_of_pairwise_le_dist hseparation
  intro r hr s hs hne
  simpa [Real.dist_eq] using hroots hr hs hne

/-- The root set is discrete for the same literal separation scale. -/
theorem isDiscrete_root_set (profile : UniformlySeparatedSimpleRootProfile) :
    IsDiscrete profile.roots := by
  rcases profile.exists_root_separation with ⟨separation, hseparation, hroots⟩
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro r hr
  refine ⟨Metric.ball r (separation / 2), Metric.isOpen_ball, ?_⟩
  ext s
  constructor
  · rintro ⟨hsball, hsroot⟩
    have hdist : dist s r < separation / 2 := by simpa [Metric.mem_ball] using hsball
    by_cases hsr : s = r
    · simp [hsr]
    · have hseparated : separation ≤ |s - r| := hroots hsroot hr hsr
      have hstrict : |s - r| < separation / 2 := by simpa [Real.dist_eq] using hdist
      linarith
  · intro hs
    have hsr : s = r := by simpa using hs
    subst s
    constructor
    · simpa [Metric.mem_ball] using half_pos hseparation
    · exact hr

/-- Every bounded region meets only finitely many literal roots.  This is the
local-finiteness input needed before a quantitative Gaussian packing argument
can sum shells at infinity. -/
theorem finite_isBounded_inter_root_set (profile : UniformlySeparatedSimpleRootProfile)
    {K : Set ℝ} (hK : Bornology.IsBounded K) :
    (K ∩ profile.roots).Finite := by
  exact Metric.finite_isBounded_inter_isClosed (isDiscrete_root_set profile) hK
    (isClosed_root_set profile)

/-- The literal one-dimensional physical intervals used for Gaussian packing.
Their radius is derived from, rather than additional to, the root-separation
scale. -/
def rootPackingInterval (r separation : ℝ) : Set ℝ :=
  {x | |x - r| < separation / 4}

/-- The physical packing interval is an ordinary open interval, making its
measurability and Lebesgue volume explicit for the forthcoming finite packing
integral. -/
theorem rootPackingInterval_eq_Ioo (r separation : ℝ) :
    rootPackingInterval r separation = Ioo (r - separation / 4) (r + separation / 4) := by
  ext x
  change |x - r| < separation / 4 ↔ _
  constructor
  · intro hx
    rcases abs_lt.mp hx with ⟨hlower, hupper⟩
    constructor <;> linarith
  · intro hx
    rcases hx with ⟨hlower, hupper⟩
    apply abs_lt.mpr
    constructor <;> linarith

theorem measurableSet_rootPackingInterval (r separation : ℝ) :
    MeasurableSet (rootPackingInterval r separation) := by
  rw [rootPackingInterval_eq_Ioo]
  exact measurableSet_Ioo

theorem volume_rootPackingInterval (r separation : ℝ) :
    volume (rootPackingInterval r separation) = ENNReal.ofReal (separation / 2) := by
  rw [rootPackingInterval_eq_Ioo, Real.volume_Ioo]
  congr 1
  ring

/-- The restricted volume of a packing interval, expressed in the real form
used by Bochner set integrals. -/
theorem restrictedVolumeReal_rootPackingInterval
    {r separation : ℝ} (hseparation : 0 ≤ separation) :
    (volume.restrict (rootPackingInterval r separation)).real Set.univ = separation / 2 := by
  rw [measureReal_restrict_apply_univ, Measure.real, volume_rootPackingInterval]
  exact ENNReal.toReal_ofReal (by linarith)

/-- The literal length of a packing interval is available directly inside a
set integral; this is the left-hand coefficient in the finite packing
inequality. -/
theorem integral_const_rootPackingInterval
    {r separation c : ℝ} (hseparation : 0 ≤ separation) :
    (∫ _x in rootPackingInterval r separation, c ∂volume) = (separation / 2) * c := by
  rw [MeasureTheory.integral_const, restrictedVolumeReal_rootPackingInterval hseparation]
  simp [smul_eq_mul, mul_comm]

/-- Separation makes the packing intervals literally disjoint. This is the
one-dimensional analogue of the strict root tubes and is deliberately stated
before any integration or infinite-sum argument. -/
theorem rootPackingInterval_disjoint
    {r s separation : ℝ} (hseparation : 0 < separation)
    (hrootsep : separation ≤ |r - s|) :
    Disjoint (rootPackingInterval r separation) (rootPackingInterval s separation) := by
  refine Set.disjoint_left.2 ?_
  intro x hxr hxs
  change |x - r| < separation / 4 at hxr
  change |x - s| < separation / 4 at hxs
  have hxrt : |r - x| < separation / 4 := by simpa [abs_sub_comm] using hxr
  have hxst : |x - s| < separation / 4 := hxs
  have htriangle : |r - s| ≤ |r - x| + |x - s| := by
    calc
      |r - s| = |(r - x) + (x - s)| := by
        congr 1
        ring
      _ ≤ |r - x| + |x - s| := abs_add_le _ _
  have hsmall : |r - s| < separation / 2 := by linarith
  linarith

/-- The Gaussian weight at a root is controlled by the broader Gaussian
kernel at every point of its packing interval. This is the pointwise estimate
that will be integrated over finite disjoint interval families in P2-G2. -/
theorem gaussian_root_weight_le_packing_kernel
    {r x separation : ℝ} (hseparation : 0 < separation)
    (hx : x ∈ rootPackingInterval r separation) :
    Real.exp (-r ^ 2 / 4) ≤
      Real.exp ((separation / 4) ^ 2 / 4) * Real.exp (-x ^ 2 / 8) := by
  have hradius : 0 < separation / 4 := by linarith
  change |x - r| < separation / 4 at hx
  have hdiff : |x - r| < separation / 4 := hx
  have hsq : (x - r) ^ 2 < (separation / 4) ^ 2 := by
    rcases abs_lt.mp hdiff with ⟨hlower, hupper⟩
    nlinarith
  have hsplit : x ^ 2 ≤ 2 * r ^ 2 + 2 * (x - r) ^ 2 := by
    nlinarith [sq_nonneg (r - (x - r))]
  have hlog : -r ^ 2 / 4 ≤ (separation / 4) ^ 2 / 4 + (-x ^ 2 / 8) := by
    nlinarith
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr hlog

/-- The broader Gaussian kernel used by the packing comparison is integrable
on the full line, hence on every physical packing interval. -/
theorem integrable_packingGaussianKernel :
    Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 8)) volume := by
  have hgaussian : Integrable (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine hgaussian.congr ?_
  filter_upwards with x
  congr 1
  ring

/-- One literal root weight times its physical interval length is bounded by
the Gaussian kernel integral over that same interval.  This is a genuine
finite-measure inequality, not an informal comparison of densities. -/
theorem root_weight_length_le_packingGaussianIntegral
    {r separation : ℝ} (hseparation : 0 < separation) :
    (separation / 2) * Real.exp (-r ^ 2 / 4) ≤
      ∫ x in rootPackingInterval r separation,
        Real.exp ((separation / 4) ^ 2 / 4) * Real.exp (-x ^ 2 / 8) ∂volume := by
  let interval := rootPackingInterval r separation
  let rootWeight : ℝ := Real.exp (-r ^ 2 / 4)
  let kernel : ℝ → ℝ := fun x => Real.exp (-x ^ 2 / 8)
  let factor : ℝ := Real.exp ((separation / 4) ^ 2 / 4)
  have hinterval_finite : volume interval ≠ (⊤ : ENNReal) := by
    dsimp [interval]
    rw [volume_rootPackingInterval]
    exact ENNReal.ofReal_ne_top
  have hconstant : IntegrableOn (fun _x : ℝ => rootWeight) interval volume :=
    integrableOn_const hinterval_finite
  have hmajorant : IntegrableOn (fun x : ℝ => factor * kernel x) interval volume :=
    ((integrable_packingGaussianKernel.const_mul factor).integrableOn)
  have hpointwise : ∀ x ∈ interval, rootWeight ≤ factor * kernel x := by
    intro x hx
    simpa [interval, rootWeight, factor, kernel] using
      gaussian_root_weight_le_packing_kernel hseparation hx
  have hmono :
      (∫ _x in interval, rootWeight ∂volume) ≤ ∫ x in interval, factor * kernel x ∂volume := by
    exact setIntegral_mono_on hconstant hmajorant
      (measurableSet_rootPackingInterval r separation) hpointwise
  calc
    (separation / 2) * Real.exp (-r ^ 2 / 4) = ∫ _x in interval, rootWeight ∂volume := by
      symm
      simpa [interval, rootWeight] using
        (integral_const_rootPackingInterval (r := r) (c := rootWeight) hseparation.le)
    _ ≤ ∫ x in interval, factor * kernel x ∂volume := hmono
    _ = ∫ x in rootPackingInterval r separation,
        Real.exp ((separation / 4) ^ 2 / 4) * Real.exp (-x ^ 2 / 8) ∂volume := by
      rfl

/-- Finite physical root families satisfy one genuine packing inequality. The
index type is the literal root subtype, so no externally selected enumeration
appears. This is the finite summation stage before the countable limit. -/
theorem finite_root_packing_sum_le_integral
    (profile : UniformlySeparatedSimpleRootProfile)
    {separation : ℝ} (hseparation : 0 < separation)
    (hrootsep : ∀ ⦃r s : ℝ⦄, r ∈ profile.roots → s ∈ profile.roots → r ≠ s →
      separation ≤ |r - s|)
    (t : Finset profile.roots) :
    (∑ r ∈ t, (separation / 2) * Real.exp (-(r : ℝ) ^ 2 / 4)) ≤
      ∫ x in ⋃ r ∈ t, rootPackingInterval (r : ℝ) separation,
        Real.exp ((separation / 4) ^ 2 / 4) * Real.exp (-x ^ 2 / 8) ∂volume := by
  classical
  let cell : profile.roots → Set ℝ := fun r => rootPackingInterval (r : ℝ) separation
  let majorant : ℝ → ℝ := fun x =>
    Real.exp ((separation / 4) ^ 2 / 4) * Real.exp (-x ^ 2 / 8)
  have hmeas : ∀ r ∈ t, MeasurableSet (cell r) := by
    intro r _hr
    exact measurableSet_rootPackingInterval (r : ℝ) separation
  have hpair : Set.Pairwise (↑t) (Function.onFun Disjoint cell) := by
    intro r hr s hs hrs
    have hcoe_ne : (r : ℝ) ≠ (s : ℝ) := fun h => hrs (Subtype.ext h)
    exact rootPackingInterval_disjoint hseparation (hrootsep r.property s.property hcoe_ne)
  have hmajorant_integrable : Integrable majorant volume :=
    integrable_packingGaussianKernel.const_mul _
  have hint : ∀ r ∈ t, IntegrableOn majorant (cell r) volume := by
    intro r _hr
    exact hmajorant_integrable.integrableOn
  have hunion := integral_biUnion_finset t hmeas hpair hint
  have hsum :
      (∑ r ∈ t, (separation / 2) * Real.exp (-(r : ℝ) ^ 2 / 4)) ≤
        ∑ r ∈ t, ∫ x in cell r, majorant x ∂volume := by
    apply Finset.sum_le_sum
    intro r hr
    simpa [cell, majorant] using
      root_weight_length_le_packingGaussianIntegral (r := (r : ℝ)) hseparation
  calc
    (∑ r ∈ t, (separation / 2) * Real.exp (-(r : ℝ) ^ 2 / 4)) ≤
        ∑ r ∈ t, ∫ x in cell r, majorant x ∂volume := hsum
    _ = ∫ x in ⋃ r ∈ t, cell r, majorant x ∂volume := hunion.symm
    _ = ∫ x in ⋃ r ∈ t, rootPackingInterval (r : ℝ) separation,
        Real.exp ((separation / 4) ^ 2 / 4) * Real.exp (-x ^ 2 / 8) ∂volume := by
      rfl

/-- The separated nonperiodic profile has a genuinely summable Gaussian root
budget.  Countability is first derived from literal physical tubes, then the
countable integral identity for the same disjoint packing intervals supplies
the majorant.  No root enumeration or coefficient series is a profile field. -/
theorem summable_scaled_rootGaussian
    (profile : UniformlySeparatedSimpleRootProfile)
    {separation : ℝ} (hseparation : 0 < separation)
    (hrootsep : ∀ ⦃r s : ℝ⦄, r ∈ profile.roots → s ∈ profile.roots → r ≠ s →
      separation ≤ |r - s|) :
    Summable (fun r : profile.roots =>
      (separation / 2) * Real.exp (-(r : ℝ) ^ 2 / 4)) := by
  letI : Countable profile.roots := root_set_countable profile
  let cell : profile.roots → Set ℝ := fun r => rootPackingInterval (r : ℝ) separation
  let majorant : ℝ → ℝ := fun x =>
    Real.exp ((separation / 4) ^ 2 / 4) * Real.exp (-x ^ 2 / 8)
  have hmeas : ∀ r, MeasurableSet (cell r) := by
    intro r
    exact measurableSet_rootPackingInterval (r : ℝ) separation
  have hpair : Pairwise (Function.onFun Disjoint cell) := by
    intro r s hrs
    have hcoe_ne : (r : ℝ) ≠ (s : ℝ) := fun h => hrs (Subtype.ext h)
    exact rootPackingInterval_disjoint hseparation (hrootsep r.property s.property hcoe_ne)
  have hmajorant_integrable : Integrable majorant volume :=
    integrable_packingGaussianKernel.const_mul _
  have hsum_integrals : Summable (fun r : profile.roots =>
      ∫ x in cell r, majorant x ∂volume) :=
    (hasSum_integral_iUnion hmeas hpair hmajorant_integrable.integrableOn).summable
  apply hsum_integrals.of_nonneg_of_le
  · intro r
    positivity
  · intro r
    simpa [cell, majorant] using
      root_weight_length_le_packingGaussianIntegral (r := (r : ℝ)) hseparation

/-- Removing the positive separation scale gives the actual Gaussian root
series needed by the profile's isolated-branch budget. -/
theorem summable_rootGaussian
    (profile : UniformlySeparatedSimpleRootProfile)
    {separation : ℝ} (hseparation : 0 < separation)
    (hrootsep : ∀ ⦃r s : ℝ⦄, r ∈ profile.roots → s ∈ profile.roots → r ≠ s →
      separation ≤ |r - s|) :
    Summable (fun r : profile.roots => Real.exp (-(r : ℝ) ^ 2 / 4)) := by
  have hscale_pos : 0 < separation / 2 := by linarith
  have hscaled := summable_scaled_rootGaussian profile hseparation hrootsep
  have hdiv := hscaled.div_const (separation / 2)
  simpa [ne_of_gt hscale_pos] using hdiv

end

end VPSP.P2ProfileRootCountability

#print axioms VPSP.P2ProfileRootCountability.root_set_countable
#print axioms VPSP.P2ProfileRootCountability.isClosed_root_set
#print axioms VPSP.P2ProfileRootCountability.isDiscrete_root_set
#print axioms VPSP.P2ProfileRootCountability.finite_isBounded_inter_root_set
#print axioms VPSP.P2ProfileRootCountability.rootPackingInterval_disjoint
#print axioms VPSP.P2ProfileRootCountability.gaussian_root_weight_le_packing_kernel
#print axioms VPSP.P2ProfileRootCountability.volume_rootPackingInterval
#print axioms VPSP.P2ProfileRootCountability.integral_const_rootPackingInterval
#print axioms VPSP.P2ProfileRootCountability.root_weight_length_le_packingGaussianIntegral
#print axioms VPSP.P2ProfileRootCountability.finite_root_packing_sum_le_integral
#print axioms VPSP.P2ProfileRootCountability.summable_scaled_rootGaussian
#print axioms VPSP.P2ProfileRootCountability.summable_rootGaussian
