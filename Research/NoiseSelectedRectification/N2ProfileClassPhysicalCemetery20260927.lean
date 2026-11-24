import Research.NoiseSelectedRectification.N2ProfileClassFGeometry20260927
import Research.NoiseSelectedRectification.P1EnergyGapComplement
import Research.NoiseSelectedRectification.P2ProfileGaussianDensity

/-! A literal sheet/root-box/cemetery decomposition for the periodic simple-root
profile class. No canonical selected chart source is used. -/

namespace VPSP.N2ProfileClassPhysicalCemetery20260927

open Set Filter Topology MeasureTheory
open VPSP.P1PeriodicCleanFibreClass
open VPSP.P1PeriodicCleanFibreClass.PeriodicSimpleRootProfile
open VPSP.P1EnergyGapComplement
open VPSP.P2ProfileGaussianDensity

noncomputable section

def profileClassSheetStrip : Set (ℝ × ℝ) :=
  {z | |z.2| < 1 / 2}

def profileClassRootBox (profile : PeriodicSimpleRootProfile)
    (rho : ℝ) (r : profile.roots) (n : ℤ) : Set (ℝ × ℝ) :=
  {z | |z.1 - profile.periodicRootPoint r n| < rho ∧ |z.2 - 1| < rho}

def profileClassPhysicalRegion (profile : PeriodicSimpleRootProfile)
    (rho : ℝ) : Set (ℝ × ℝ) :=
  profileClassSheetStrip ∪ ⋃ r : profile.roots, ⋃ n : ℤ,
    profileClassRootBox profile rho r n

theorem measurableSet_profileClassSheetStrip :
    MeasurableSet profileClassSheetStrip := by
  exact (isOpen_lt ((continuous_snd : Continuous fun z : ℝ × ℝ => z.2).abs)
    continuous_const).measurableSet

theorem measurableSet_profileClassRootBox (profile : PeriodicSimpleRootProfile)
    (rho : ℝ) (r : profile.roots) (n : ℤ) :
    MeasurableSet (profileClassRootBox profile rho r n) := by
  unfold profileClassRootBox
  exact ((isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)).measurableSet

theorem measurableSet_profileClassPhysicalRegion
    (profile : PeriodicSimpleRootProfile) (rho : ℝ) :
    MeasurableSet (profileClassPhysicalRegion profile rho) := by
  unfold profileClassPhysicalRegion
  exact measurableSet_profileClassSheetStrip.union
    (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n =>
      measurableSet_profileClassRootBox profile rho r n)

theorem profileClassSheetStrip_disjoint_rootBox
    (profile : PeriodicSimpleRootProfile) {rho : ℝ}
    (hrho : rho ≤ 1 / 4) (r : profile.roots) (n : ℤ) :
    Disjoint profileClassSheetStrip (profileClassRootBox profile rho r n) := by
  apply Set.disjoint_left.mpr
  intro z hsheet hbox
  have hy : |z.2| < (1 / 2 : ℝ) := hsheet
  have hyroot : |z.2 - 1| < rho := hbox.2
  have hys := (abs_lt.mp hy).2
  have hyr := (abs_lt.mp hyroot).1
  linarith

/-- The sheet is disjoint from the entire countable root-box union at an
admissible radius; overlaps among root boxes are immaterial for the
cemetery estimate. -/
theorem profileClassSheetStrip_disjoint_rootUnion
    (profile : PeriodicSimpleRootProfile) {rho : ℝ}
    (hrho : rho ≤ 1 / 4) :
    Disjoint profileClassSheetStrip
      (⋃ r : profile.roots, ⋃ n : ℤ, profileClassRootBox profile rho r n) := by
  apply Set.disjoint_iUnion_right.mpr
  intro r
  apply Set.disjoint_iUnion_right.mpr
  intro n
  exact profileClassSheetStrip_disjoint_rootBox profile hrho r n

/-- A one-dimensional, directly checkable gap for the literal periodic
profile outside all root intervals. -/
def HasProfileClassExteriorGap (profile : PeriodicSimpleRootProfile)
    (rho eta : ℝ) : Prop :=
  0 < rho ∧ 0 < eta ∧
    ∀ s : ℝ, (∀ r : profile.roots, ∀ n : ℤ,
      rho ≤ |s - profile.periodicRootPoint r n|) → eta ≤ |profile.g s|

def profileClassExteriorCore (profile : PeriodicSimpleRootProfile)
    (rho : ℝ) : Set ℝ :=
  Set.Icc 0 profile.period ∩
    ⋂ r : profile.roots, ⋂ n : ℤ,
      {s | rho ≤ |s - profile.periodicRootPoint r n|}

theorem isCompact_profileClassExteriorCore (profile : PeriodicSimpleRootProfile)
    (rho : ℝ) : IsCompact (profileClassExteriorCore profile rho) := by
  apply isCompact_Icc.inter_right
  apply isClosed_iInter
  intro r
  apply isClosed_iInter
  intro n
  exact isClosed_le continuous_const ((continuous_id.sub continuous_const).abs)

theorem profileClassExteriorCore_abs_g_pos (profile : PeriodicSimpleRootProfile)
    {rho : ℝ} (hrho : 0 < rho) {s : ℝ}
    (hs : s ∈ profileClassExteriorCore profile rho) : 0 < |profile.g s| := by
  have hne : profile.g s ≠ 0 := by
    intro hzero
    obtain ⟨n, r, hr, heq⟩ := (profile.root_catalogue s).mp hzero
    have haway := (Set.mem_iInter.mp (Set.mem_iInter.mp hs.2 ⟨r, hr⟩) n)
    change rho ≤ |s - profile.periodicRootPoint r n| at haway
    simp [periodicRootPoint, heq] at haway
    linarith
  exact abs_pos.mpr hne

theorem exists_profileClass_period_shift_into_core_interval
    (profile : PeriodicSimpleRootProfile) (s : ℝ) :
    ∃ k : ℤ, 0 ≤ s + (k : ℝ) * profile.period ∧
      s + (k : ℝ) * profile.period ≤ profile.period := by
  let k : ℤ := -⌊s / profile.period⌋
  have hfloor : (⌊s / profile.period⌋ : ℝ) ≤ s / profile.period :=
    Int.floor_le _
  have hceil : s / profile.period < (⌊s / profile.period⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hmul : s / profile.period * profile.period = s := by
    field_simp [ne_of_gt profile.period_pos]
  refine ⟨k, ?_⟩
  dsimp [k]
  push_cast
  have h1 := mul_le_mul_of_nonneg_right hfloor profile.period_pos.le
  have h2 := mul_lt_mul_of_pos_right hceil profile.period_pos
  rw [hmul] at h1 h2
  constructor <;> nlinarith

/-- The periodic finite-root profile itself supplies the exterior gap;
`rho` may be any fixed positive number. -/
theorem exists_profileClassExteriorGap (profile : PeriodicSimpleRootProfile)
    {rho : ℝ} (hrho : 0 < rho) :
    ∃ eta : ℝ, HasProfileClassExteriorGap profile rho eta := by
  let K := profileClassExteriorCore profile rho
  have hK : IsCompact K := isCompact_profileClassExteriorCore profile rho
  have hpositive : ∀ s ∈ K, (0 : ℝ) < |profile.g s| := by
    intro s hs
    exact profileClassExteriorCore_abs_g_pos profile hrho hs
  obtain ⟨eta, heta, hbound⟩ := hK.exists_forall_le'
    ((profile.contDiff_three.continuous).abs).continuousOn hpositive
  refine ⟨eta, hrho, heta, ?_⟩
  intro s haway
  obtain ⟨k, hlow, hhigh⟩ :=
    exists_profileClass_period_shift_into_core_interval profile s
  let t := s + (k : ℝ) * profile.period
  have htaway : ∀ r : profile.roots, ∀ n : ℤ,
      rho ≤ |t - profile.periodicRootPoint r n| := by
    intro r n
    have h := haway r (n - k)
    have heq : t - profile.periodicRootPoint r n =
        s - profile.periodicRootPoint r (n - k) := by
      simp only [t, periodicRootPoint]
      push_cast
      ring
    rw [heq]
    exact h
  have htK : t ∈ K := by
    refine ⟨⟨hlow, hhigh⟩, ?_⟩
    apply Set.mem_iInter.mpr
    intro r
    apply Set.mem_iInter.mpr
    intro n
    exact htaway r n
  have hperiod : Function.Periodic profile.g profile.period := profile.periodic
  have hvalue : profile.g t = profile.g s := by
    simpa [t, mul_comm] using (hperiod.int_mul k) s
  simpa [hvalue] using hbound t htK

/-- The exact two-dimensional residual gap on the physical cemetery. -/
theorem profileClass_energy_gap_on_cemetery
    (profile : PeriodicSimpleRootProfile) {rho eta : ℝ}
    (hgap : HasProfileClassExteriorGap profile rho eta)
    (z : ℝ × ℝ) (hz : z ∉ profileClassPhysicalRegion profile rho) :
    min (rho ^ 2 / 4) (eta ^ 2 / 4) ≤ profile.energy z := by
  have hrho : 0 < rho := hgap.1
  have heta : 0 < eta := hgap.2.1
  have hsheet : z ∉ profileClassSheetStrip := by
    intro hs
    exact hz (Or.inl hs)
  have hyhalf : (1 / 2 : ℝ) ≤ |z.2| := by
    change ¬ |z.2| < (1 / 2 : ℝ) at hsheet
    exact le_of_not_gt hsheet
  have hy_sq : (1 / 4 : ℝ) ≤ z.2 ^ 2 := by
    have hsq := (sq_le_sq₀ (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (abs_nonneg z.2)).mpr hyhalf
    norm_num [sq_abs] at hsq ⊢
    exact hsq
  by_cases hyfar : rho ≤ |z.2 - 1|
  · have hyfar_sq : rho ^ 2 ≤ (z.2 - 1) ^ 2 := by
      have h := (sq_le_sq₀ hrho.le (abs_nonneg (z.2 - 1))).mpr hyfar
      simpa [sq_abs] using h
    have hproduct : rho ^ 2 / 4 ≤ z.2 ^ 2 * (z.2 - 1) ^ 2 := by
      calc
        rho ^ 2 / 4 = (1 / 4 : ℝ) * rho ^ 2 := by ring
        _ ≤ z.2 ^ 2 * (z.2 - 1) ^ 2 :=
          mul_le_mul hy_sq hyfar_sq (sq_nonneg _) (by positivity)
    have henergy : rho ^ 2 / 4 ≤ profile.energy z := by
      unfold PeriodicSimpleRootProfile.energy PeriodicSimpleRootProfile.forward
      nlinarith [sq_nonneg (z.2 * profile.g z.1)]
    exact (min_le_left _ _).trans henergy
  · have hynear : |z.2 - 1| < rho := lt_of_not_ge hyfar
    have hxaway : ∀ r : profile.roots, ∀ n : ℤ,
        rho ≤ |z.1 - profile.periodicRootPoint r n| := by
      intro r n
      by_contra hnot
      have hxnear : |z.1 - profile.periodicRootPoint r n| < rho :=
        lt_of_not_ge hnot
      apply hz
      right
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨n, ⟨hxnear, hynear⟩⟩⟩
    have hg : eta ≤ |profile.g z.1| := hgap.2.2 z.1 hxaway
    have hg_sq : eta ^ 2 ≤ profile.g z.1 ^ 2 := by
      have h := (sq_le_sq₀ heta.le (abs_nonneg (profile.g z.1))).mpr hg
      simpa [sq_abs] using h
    have hproduct : eta ^ 2 / 4 ≤ z.2 ^ 2 * profile.g z.1 ^ 2 := by
      calc
        eta ^ 2 / 4 = (1 / 4 : ℝ) * eta ^ 2 := by ring
        _ ≤ z.2 ^ 2 * profile.g z.1 ^ 2 :=
          mul_le_mul hy_sq hg_sq (sq_nonneg _) (by positivity)
    have henergy : eta ^ 2 / 4 ≤ profile.energy z := by
      unfold PeriodicSimpleRootProfile.energy PeriodicSimpleRootProfile.forward
      nlinarith [sq_nonneg (z.2 * (z.2 - 1))]
    exact (min_le_right _ _).trans henergy

def profileClassDensity (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : ℝ :=
  gaussianPrior z * Real.exp (-(profile.energy z / (2 * epsilon ^ 2)))

theorem profileClassDensity_nonneg (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) : 0 ≤ profileClassDensity profile epsilon z := by
  exact mul_nonneg (gaussianPrior_nonneg z) (Real.exp_nonneg _)

theorem profileClassDensity_le_prior (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) (z : ℝ × ℝ) :
    profileClassDensity profile epsilon z ≤ gaussianPrior z := by
  unfold profileClassDensity
  have henergy : 0 ≤ profile.energy z := by
    unfold PeriodicSimpleRootProfile.energy
    positivity
  have hneg : -(profile.energy z / (2 * epsilon ^ 2)) ≤ 0 := by
    have hdiv : 0 ≤ profile.energy z / (2 * epsilon ^ 2) :=
      div_nonneg henergy (by positivity)
    linarith
  have hlikelihood : Real.exp (-(profile.energy z / (2 * epsilon ^ 2))) ≤ 1 := by
    simpa using (Real.exp_le_exp.mpr hneg)
  exact mul_le_of_le_one_right (gaussianPrior_nonneg z) hlikelihood

theorem integrable_profileClassDensity (profile : PeriodicSimpleRootProfile)
    (epsilon : ℝ) : Integrable (profileClassDensity profile epsilon) volume := by
  refine integrable_gaussianPrior.mono' ?_ ?_
  · have hcontinuous : Continuous (profileClassDensity profile epsilon) := by
      unfold profileClassDensity PeriodicSimpleRootProfile.energy
        PeriodicSimpleRootProfile.forward gaussianPrior
      have hg : Continuous profile.g := profile.contDiff_three.continuous
      fun_prop
    exact hcontinuous.aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg
      (profileClassDensity_nonneg profile epsilon z)]
    exact profileClassDensity_le_prior profile epsilon z

/-- Exact all-plane evidence split for the true profile-class density. -/
theorem profileClass_fullDensity_eq_sheet_add_root_add_cemetery
    (profile : PeriodicSimpleRootProfile) {rho epsilon : ℝ}
    (hrho : rho ≤ 1 / 4) :
    (∫ z : ℝ × ℝ, profileClassDensity profile epsilon z ∂volume) =
      (∫ z in profileClassSheetStrip,
        profileClassDensity profile epsilon z ∂volume) +
      (∫ z in ⋃ r : profile.roots, ⋃ n : ℤ,
        profileClassRootBox profile rho r n,
        profileClassDensity profile epsilon z ∂volume) +
      (∫ z in (profileClassPhysicalRegion profile rho)ᶜ,
        profileClassDensity profile epsilon z ∂volume) := by
  let roots : Set (ℝ × ℝ) := ⋃ r : profile.roots, ⋃ n : ℤ,
    profileClassRootBox profile rho r n
  let region := profileClassPhysicalRegion profile rho
  have hroots_measurable : MeasurableSet roots := by
    dsimp [roots]
    exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun n =>
      measurableSet_profileClassRootBox profile rho r n
  have hregion : region = profileClassSheetStrip ∪ roots := rfl
  have hregion_measurable : MeasurableSet region :=
    measurableSet_profileClassPhysicalRegion profile rho
  have hdisjoint : Disjoint profileClassSheetStrip roots :=
    profileClassSheetStrip_disjoint_rootUnion profile hrho
  have hintegrable := integrable_profileClassDensity profile epsilon
  have htwo := MeasureTheory.setIntegral_union hdisjoint hroots_measurable
    hintegrable.integrableOn hintegrable.integrableOn
  have hthree := MeasureTheory.integral_add_compl hregion_measurable hintegrable
  calc
    (∫ z : ℝ × ℝ, profileClassDensity profile epsilon z ∂volume) =
        (∫ z in region, profileClassDensity profile epsilon z ∂volume) +
        (∫ z in regionᶜ, profileClassDensity profile epsilon z ∂volume) :=
      hthree.symm
    _ = (∫ z in profileClassSheetStrip,
          profileClassDensity profile epsilon z ∂volume) +
        (∫ z in roots, profileClassDensity profile epsilon z ∂volume) +
        (∫ z in regionᶜ, profileClassDensity profile epsilon z ∂volume) := by
      rw [hregion, htwo]
    _ = _ := rfl

/-- The true Gaussian cemetery mass is exponentially small, with no
auxiliary atlas or synthetic branch weights. -/
theorem profileClass_cemetery_mass_bound
    (profile : PeriodicSimpleRootProfile) {rho eta epsilon : ℝ}
    (hgap : HasProfileClassExteriorGap profile rho eta)
    (hepsilon : 0 < epsilon) :
    (∫ z in (profileClassPhysicalRegion profile rho)ᶜ,
      profileClassDensity profile epsilon z ∂volume) ≤
      Real.exp (-(min (rho ^ 2 / 4) (eta ^ 2 / 4) /
        (2 * epsilon ^ 2))) *
        ∫ z : ℝ × ℝ, gaussianPrior z ∂volume := by
  let gap : ℝ := min (rho ^ 2 / 4) (eta ^ 2 / 4)
  let c : ℝ := Real.exp (-(gap / (2 * epsilon ^ 2)))
  let cemetery : Set (ℝ × ℝ) := (profileClassPhysicalRegion profile rho)ᶜ
  have hmeas : MeasurableSet cemetery :=
    (measurableSet_profileClassPhysicalRegion profile rho).compl
  have hpointwise : ∀ z ∈ cemetery,
      profileClassDensity profile epsilon z ≤ c * gaussianPrior z := by
    intro z hz
    have henergy := profileClass_energy_gap_on_cemetery profile hgap z hz
    have hdenom : 0 < 2 * epsilon ^ 2 := by positivity
    have hquot : gap / (2 * epsilon ^ 2) ≤
        profile.energy z / (2 * epsilon ^ 2) :=
      (div_le_div_iff_of_pos_right hdenom).2 henergy
    have hexp : Real.exp (-(profile.energy z / (2 * epsilon ^ 2))) ≤ c := by
      exact Real.exp_le_exp.mpr (neg_le_neg hquot)
    unfold profileClassDensity
    simpa [c, mul_comm] using
      (mul_le_mul_of_nonneg_left hexp (gaussianPrior_nonneg z))
  have hprior_integrable : Integrable (fun z : ℝ × ℝ => c * gaussianPrior z) volume :=
    integrable_gaussianPrior.const_mul c
  have hprior_nonneg : 0 ≤ᵐ[volume] fun z : ℝ × ℝ => c * gaussianPrior z := by
    filter_upwards with z
    exact mul_nonneg (Real.exp_nonneg _) (gaussianPrior_nonneg z)
  have hset :
      ∫ z in cemetery, profileClassDensity profile epsilon z ∂volume ≤
        ∫ z in cemetery, c * gaussianPrior z ∂volume := by
    refine setIntegral_mono_on (integrable_profileClassDensity profile epsilon).integrableOn
      hprior_integrable.integrableOn hmeas ?_
    intro z hz
    exact hpointwise z hz
  have hfull :
      ∫ z in cemetery, c * gaussianPrior z ∂volume ≤
        ∫ z : ℝ × ℝ, c * gaussianPrior z ∂volume :=
    setIntegral_le_integral hprior_integrable hprior_nonneg
  calc
    ∫ z in cemetery, profileClassDensity profile epsilon z ∂volume ≤
        ∫ z in cemetery, c * gaussianPrior z ∂volume := hset
    _ ≤ ∫ z : ℝ × ℝ, c * gaussianPrior z ∂volume := hfull
    _ = c * ∫ z : ℝ × ℝ, gaussianPrior z ∂volume := by
      rw [integral_const_mul]

/-- The complement is negligible at the isolated-branch scale ε². -/
theorem profileClass_cemetery_mass_secondOrder_tendsto_zero
    (profile : PeriodicSimpleRootProfile) {rho eta : ℝ}
    (hgap : HasProfileClassExteriorGap profile rho eta) :
    Tendsto (fun epsilon : ℝ =>
      (∫ z in (profileClassPhysicalRegion profile rho)ᶜ,
        profileClassDensity profile epsilon z ∂volume) / epsilon ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let gap : ℝ := min (rho ^ 2 / 4) (eta ^ 2 / 4)
  let A : ℝ := ∫ z : ℝ × ℝ, gaussianPrior z ∂volume
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact lt_min (by have := hgap.1; positivity) (by have := hgap.2.1; positivity)
  have hA : 0 ≤ A := integral_nonneg fun z => gaussianPrior_nonneg z
  have htail := rescaled_energyGap_tail_tendsto_zero hgap_pos 2
  have hupper : Tendsto (fun epsilon : ℝ =>
      A * (Real.exp (-gap / (2 * epsilon ^ 2)) / epsilon ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A)
      (𝓝[>] (0 : ℝ)) (𝓝 A)).mul htail)
  apply squeeze_zero'
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have heps : 0 < epsilon := hepsilon
    exact div_nonneg
      (setIntegral_nonneg (measurableSet_profileClassPhysicalRegion profile rho).compl
        fun z _ => profileClassDensity_nonneg profile epsilon z)
      (sq_nonneg epsilon)
  · filter_upwards [self_mem_nhdsWithin] with epsilon hepsilon
    have heps : 0 < epsilon := hepsilon
    have hmass := profileClass_cemetery_mass_bound profile hgap heps
    calc
      (∫ z in (profileClassPhysicalRegion profile rho)ᶜ,
        profileClassDensity profile epsilon z ∂volume) / epsilon ^ 2 ≤
          (Real.exp (-(gap / (2 * epsilon ^ 2))) * A) / epsilon ^ 2 := by
            exact div_le_div_of_nonneg_right hmass (sq_nonneg epsilon)
      _ = A * (Real.exp (-gap / (2 * epsilon ^ 2)) / epsilon ^ 2) := by
        ring
  · exact hupper

/-- No exterior-gap field is required: every periodic simple-root profile
admits an explicit positive box radius with `o(ε²)` cemetery mass. -/
theorem exists_profileClass_cemetery_secondOrder_tendsto_zero
    (profile : PeriodicSimpleRootProfile) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 / 4 ∧
      Tendsto (fun epsilon : ℝ =>
        (∫ z in (profileClassPhysicalRegion profile rho)ᶜ,
          profileClassDensity profile epsilon z ∂volume) / epsilon ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨eta, hgap⟩ := exists_profileClassExteriorGap profile
    (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨1 / 4, by norm_num, le_refl _,
    profileClass_cemetery_mass_secondOrder_tendsto_zero profile hgap⟩

end
end VPSP.N2ProfileClassPhysicalCemetery20260927

#print axioms VPSP.N2ProfileClassPhysicalCemetery20260927.profileClass_energy_gap_on_cemetery
#print axioms VPSP.N2ProfileClassPhysicalCemetery20260927.profileClass_fullDensity_eq_sheet_add_root_add_cemetery
#print axioms VPSP.N2ProfileClassPhysicalCemetery20260927.exists_profileClassExteriorGap
#print axioms VPSP.N2ProfileClassPhysicalCemetery20260927.profileClass_cemetery_mass_bound
#print axioms VPSP.N2ProfileClassPhysicalCemetery20260927.profileClass_cemetery_mass_secondOrder_tendsto_zero
#print axioms VPSP.N2ProfileClassPhysicalCemetery20260927.exists_profileClass_cemetery_secondOrder_tendsto_zero
