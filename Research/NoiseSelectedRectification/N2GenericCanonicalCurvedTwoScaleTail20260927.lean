import Research.NoiseSelectedRectification.N2GenericCanonicalRetractionOwnerCharge20260927
import Research.NoiseSelectedRectification.N2CurvedChartOwnerIncidenceTransfer20260927

/-! A conditional two-scale tail for the literal canonical near-level allocation.
The chart uses exactly the same selected cells; its domination and small-ball
inputs are explicit and independent of intrinsic `G_q` estimates. -/

namespace VPSP.N2GenericCanonicalCurvedTwoScaleTail20260927

open Set MeasureTheory Filter Topology
open scoped ENNReal
open VPSP.P2NSRSFibreSkeleton VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSStratumOwnership VPSP.P2NSRSCanonicalPhysicalRegion
open VPSP.P2NSRSNearLevelPhysicalAllocation
open VPSP.P2NSRSCanonicalComplementSuppression
open VPSP.P2NSRSCountableOwnershipCover
open VPSP.N2ActualSelectedTailPriorMass20260926
open VPSP.N2CanonicalSelectedBoundaryOwner20260927
open VPSP.N2GenericCanonicalRetractionOwnerCharge20260927
open VPSP.N2GenericCommonFrameIncidenceCharge20260927
open VPSP.N2CurvedChartOwnerIncidenceTransfer20260927

noncomputable section

/-- Same-index chart incidence for a low-residual point in the literal
canonical selected cell. -/
theorem canonical_sublevel_chart_commonFrameIncidence
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    {A T : Type*} [MetricSpace A] [MetricSpace T]
    (chart : NSRSAmbient d → A × T)
    (U Z : ℕ → Set (A × T))
    (hcell : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
        chart z ∈ disjointifyCover U n)
    (htrace : ∀ n p,
      p ∈ selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n →
        chart p ∈ Z n)
    (projection : NSRSAmbient d → NSRSAmbient d)
    (hsource : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ nearLevelCanonicalAllocationSource
        data hclean howner hnonescape hne n)
    (hzero : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ data.zeroFibre)
    {kappa L : ℝ} (hkappa : 0 ≤ kappa) (hL : 0 ≤ L)
    (hdist : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      dist z (projection z) ≤ kappa * ‖data.residual z‖)
    (hchartLip : ∀ z w, dist (chart z) (chart w) ≤ L * dist z w)
    (n : ℕ) {t : ℝ} (ht : 0 < t) {z : NSRSAmbient d}
    (hz : z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n)
    (hres : ‖data.residual z‖ ≤ t) :
    chart z ∈ disjointifyCover U n ∩
      Metric.thickening ((L * kappa + 1) * t) (Z n) := by
  refine ⟨hcell n z hz, ?_⟩
  have hp := canonical_projection_mem_boundaryOwnerZeroTrace
    data hclean howner hnonescape hne projection hsource hzero n hz
  apply Metric.mem_thickening_iff.mpr
  refine ⟨chart (projection z), htrace n (projection z) hp, ?_⟩
  have hnorm : 0 ≤ ‖data.residual z‖ := norm_nonneg _
  have hfirst := hchartLip z (projection z)
  have hsecond := hdist n z hz
  have hthird : L * (kappa * ‖data.residual z‖) ≤ L * (kappa * t) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hres hkappa) hL
  have hstrict : L * (kappa * t) < (L * kappa + 1) * t := by
    nlinarith
  exact hfirst.trans_lt ((mul_le_mul_of_nonneg_left hsecond hL).trans_lt
    (hthird.trans_lt hstrict))

/-- The four independent obligations (source-preserving retraction, aligned
chart pushforward domination, normal small-ball, tangent tightness) produce
a vanishing normalized Gaussian tail on the original allocation. -/
theorem exists_eventual_actualSelected_gaussian_tail_of_curved_twoScale
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (hnonescape : HasCanonicalNearLevelNonescape data hclean howner)
    (hne : data.zeroFibre.Nonempty)
    (mu : Measure (NSRSAmbient d)) [IsProbabilityMeasure mu]
    {A T : Type*} [MetricSpace A] [MeasurableSpace A]
    [MetricSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace (A × T)]
    (chart : NSRSAmbient d → A × T) (hchart : Measurable chart)
    (U : ℕ → Set (A × T)) (hopen : ∀ n, IsOpen (U n))
    (Z : ℕ → Set (A × T)) (a0 : A)
    (hzeroFrame : ∀ n p, p ∈ Z n → p.1 = a0)
    (hcover : ∀ s : T, (a0, s) ∈ ⋃ n, U n)
    (hcell : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
        chart z ∈ disjointifyCover U n)
    (htrace : ∀ n p,
      p ∈ selectedBoundaryOwnerZeroTrace data hclean howner hnonescape hne n →
        chart p ∈ Z n)
    (projection : NSRSAmbient d → NSRSAmbient d)
    (hsource : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ nearLevelCanonicalAllocationSource
        data hclean howner hnonescape hne n)
    (hzero : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      projection z ∈ data.zeroFibre)
    {kappa L : ℝ} (hkappa : 0 ≤ kappa) (hL : 0 ≤ L)
    (hdist : ∀ n z,
      z ∈ nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne n →
      dist z (projection z) ≤ kappa * ‖data.residual z‖)
    (hchartLip : ∀ z w, dist (chart z) (chart w) ≤ L * dist z w)
    (normal : Measure A) (tangent : Measure T)
    [IsFiniteMeasure normal] [IsFiniteMeasure tangent]
    (M : ℝ) (hM : 0 ≤ M)
    (hdom : Measure.map chart mu ≤
      ENNReal.ofReal M • (normal.prod tangent))
    (q : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hnormal : ∀ radius : ℝ, 0 < radius →
      normal (Metric.ball a0 radius) ≤ ENNReal.ofReal (D * radius ^ q))
    (htight : ∀ theta : ℝ, 0 < theta →
      ∃ K : Set T, IsCompact K ∧ tangent.real Kᶜ ≤ theta)
    {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ᶠ epsilon : ℝ in 𝓝[>] (0 : ℝ),
      (∫ z in allocatedTail
          (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne) N,
          residualGaussianLikelihood data epsilon z ∂mu) / epsilon ^ q < eta := by
  let B : ℝ := L * kappa + 1
  have hB : 0 < B := by dsimp [B]; nlinarith [mul_nonneg hL hkappa]
  let S : ℕ → Set (NSRSAmbient d) :=
    allocatedTail (nearLevelCanonicalAllocatedCell data hclean howner hnonescape hne)
  let rho : NSRSAmbient d → ℝ := fun z => ‖data.residual z‖
  have hrho : Measurable rho := by
    unfold rho NSRSFibreSkeleton.residual
    exact ((hclean.1.continuous.sub continuous_const).norm).measurable
  have hS : ∀ N, MeasurableSet (S N) := by
    intro N
    exact measurableSet_allocatedTail _
      (measurableSet_nearLevelCanonicalAllocatedCell
        data hclean howner hnonescape hne) N
  have hvolume : ∀ theta : ℝ, 0 < theta →
      ∃ N : ℕ, ∃ delta : ℝ, 0 < delta ∧
        ∀ t : ℝ, 0 < t → t ≤ delta / 2 →
          mu.real (S N ∩ {z | rho z ≤ t}) ≤ theta * t ^ q := by
    intro theta htheta
    let theta' := theta / (B ^ q + 1)
    have hden : 0 < B ^ q + 1 := by positivity
    have htheta' : 0 < theta' := div_pos htheta hden
    obtain ⟨N, delta0, hdelta0, hcharge⟩ :=
      exists_initial_curvedChart_incidencePreimage_small_power_charge
        mu chart hchart U hopen Z a0 hzeroFrame hcover normal tangent
        q D hD hnormal htight M hM hdom htheta'
    let delta := delta0 / B
    have hdelta : 0 < delta := div_pos hdelta0 hB
    refine ⟨N, delta, hdelta, ?_⟩
    intro t ht htdelta
    have hBt : 0 < B * t := mul_pos hB ht
    have hBtDelta : B * t < delta0 := by
      dsimp [delta] at htdelta
      apply lt_of_le_of_lt ?_ (half_lt_self hdelta0)
      calc
        B * t ≤ B * (delta0 / B / 2) :=
          mul_le_mul_of_nonneg_left htdelta hB.le
        _ = delta0 / 2 := by field_simp [ne_of_gt hB]
    have hsubset : S N ∩ {z | rho z ≤ t} ⊆
        chart ⁻¹' commonFrameIncidenceTube U Z N (B * t) := by
      intro z hz
      obtain ⟨n, hn, hzn⟩ := Set.mem_iUnion₂.mp hz.1
      change chart z ∈ commonFrameIncidenceTube U Z N (B * t)
      unfold commonFrameIncidenceTube
      exact Set.mem_iUnion₂.mpr ⟨n, hn,
        canonical_sublevel_chart_commonFrameIncidence
          data hclean howner hnonescape hne chart U Z hcell htrace
          projection hsource hzero hkappa hL hdist hchartLip n ht hzn hz.2⟩
    have hbound := (measureReal_mono hsubset).trans
      (hcharge (B * t) hBt hBtDelta)
    have hcoef : theta' * B ^ q ≤ theta := by
      dsimp [theta']
      have hle : B ^ q ≤ B ^ q + 1 := by linarith
      have hdiv : theta / (B ^ q + 1) * (B ^ q + 1) = theta := by
        field_simp [ne_of_gt hden]
      exact (mul_le_mul_of_nonneg_left hle (div_nonneg htheta.le hden.le)).trans_eq hdiv
    calc
      mu.real (S N ∩ {z | rho z ≤ t}) ≤ theta' * (B * t) ^ q := hbound
      _ = (theta' * B ^ q) * t ^ q := by rw [mul_pow]; ring
      _ ≤ theta * t ^ q :=
        mul_le_mul_of_nonneg_right hcoef (pow_nonneg ht.le _)
  have htail := exists_eventual_gaussianTail_of_twoScaleVolumeCharge
    mu rho hrho (fun z => norm_nonneg _) S hS q hvolume heta
  simpa only [S, rho, VPSP.P2SublevelEvidencePowerLaw.gaussianLikelihood,
    residualGaussianLikelihood] using htail

end
end VPSP.N2GenericCanonicalCurvedTwoScaleTail20260927

#print axioms VPSP.N2GenericCanonicalCurvedTwoScaleTail20260927.canonical_sublevel_chart_commonFrameIncidence
#print axioms VPSP.N2GenericCanonicalCurvedTwoScaleTail20260927.exists_eventual_actualSelected_gaussian_tail_of_curved_twoScale
