import Research.NoiseSelectedRectification.P2NSRSStratumOwnership
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionWitness
import Research.NoiseSelectedRectification.P2NonperiodicSheetGeometry
import Research.NoiseSelectedRectification.P1CleanStratumBorelPivotAtlas

/-!
# Literal local ownership for the NSR-S positive witnesses

N0's skeleton deliberately admits arbitrary measurable decompositions of the
same fibre.  N1 needs the stronger *derived* fact that a declared branch owns
the entire literal fibre in a neighbourhood of each of its points.  This file
checks that fact on both actual positive calibrations after transporting their
product coordinates to the Euclidean ambient used by `NSRSFibreSkeleton`.

The periodic witness has one noncompact sheet and countably many isolated
points; its proof uses explicit half-unit rectangles and the integer spacing.
The nonperiodic calibration has one literal sheet, hence owns the whole fibre
globally.  Neither result stores an atlas, a summability budget, or a
posterior estimate in the NSR-S data.
-/

namespace VPSP.P2NSRSPositiveWitnessOwnership

open Filter Set Topology
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P2NonperiodicSheetGeometry
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1ProjectedFibreCompatibility

noncomputable section

abbrev Plane := NSRSAmbient 2

def planeToPair (x : Plane) : ℝ × ℝ :=
  ((EuclideanSpace.equiv (Fin 2) ℝ x) 0, (EuclideanSpace.equiv (Fin 2) ℝ x) 1)

def pairToPlane (x : ℝ × ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x.1, x.2]

/-- The product-to-plane transport as an explicit continuous linear map.
The witness originally used plain functions because only the fibre geometry
was needed there.  The bundled form is added for the NSR-S derivative route:
it makes the Euclidean/product transport visible rather than silently
identifying their norms. -/
noncomputable def pairToPlaneLinear : (ℝ × ℝ) →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The reverse coordinate transport as an explicit continuous linear map. -/
noncomputable def planeToPairLinear : Plane →L[ℝ] (ℝ × ℝ) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

theorem pairToPlaneLinear_apply (x : ℝ × ℝ) : pairToPlaneLinear x = pairToPlane x := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [pairToPlaneLinear, pairToPlane]

theorem planeToPairLinear_apply (x : Plane) : planeToPairLinear x = planeToPair x := by
  apply Prod.ext <;> simp [planeToPairLinear, planeToPair]

theorem planeToPair_pairToPlane (x : ℝ × ℝ) : planeToPair (pairToPlane x) = x := by
  apply Prod.ext <;> simp [planeToPair, pairToPlane]

theorem pairToPlane_planeToPair (x : Plane) : pairToPlane (planeToPair x) = x := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [planeToPair, pairToPlane]

theorem pairToPlane_injective : Function.Injective pairToPlane := by
  intro x y hxy
  simpa only [planeToPair_pairToPlane] using congrArg planeToPair hxy

/-- Each literal Euclidean coordinate is controlled by the ambient norm. -/
theorem abs_planeToPair_fst_le_norm (x : Plane) : |(planeToPair x).1| ≤ ‖x‖ := by
  change ‖x.ofLp 0‖ ≤ ‖x‖
  exact PiLp.norm_apply_le _ _

/-- The second coordinate bound is recorded separately so later transport
arguments do not appeal to an implicit coordinate symmetry. -/
theorem abs_planeToPair_snd_le_norm (x : Plane) : |(planeToPair x).2| ≤ ‖x‖ := by
  change ‖x.ofLp 1‖ ≤ ‖x‖
  exact PiLp.norm_apply_le _ _

/-- The native product max norm is bounded by the actual Euclidean norm. -/
theorem prod_norm_le_norm_pairToPlane (w : ℝ × ℝ) : ‖w‖ ≤ ‖pairToPlane w‖ := by
  rw [Prod.norm_def]
  apply max_le
  · have h := abs_planeToPair_fst_le_norm (pairToPlane w)
    simpa [planeToPair_pairToPlane] using h
  · have h := abs_planeToPair_snd_le_norm (pairToPlane w)
    simpa [planeToPair_pairToPlane] using h

/-- The reverse transport has the explicit dimension-two comparison constant
`sqrt 2`; raw product coordinates are not treated as Euclidean isometries. -/
theorem norm_pairToPlane_le_sqrt_two_prod_norm (w : ℝ × ℝ) :
    ‖pairToPlane w‖ ≤ Real.sqrt 2 * ‖w‖ := by
  have hw1 : |w.1| ≤ ‖w‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hw2 : |w.2| ≤ ‖w‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  have hw1sq : w.1 ^ 2 ≤ ‖w‖ ^ 2 := by
    have := (sq_le_sq₀ (abs_nonneg w.1) (norm_nonneg w)).mpr hw1
    simpa [sq_abs] using this
  have hw2sq : w.2 ^ 2 ≤ ‖w‖ ^ 2 := by
    have := (sq_le_sq₀ (abs_nonneg w.2) (norm_nonneg w)).mpr hw2
    simpa [sq_abs] using this
  have hplane_sq : ‖pairToPlane w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [pairToPlane]
    nlinarith
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := by norm_num
  have hright_nonneg : 0 ≤ Real.sqrt 2 * ‖w‖ := by positivity
  have hsquares : ‖pairToPlane w‖ ^ 2 ≤ (Real.sqrt 2 * ‖w‖) ^ 2 := by
    rw [mul_pow, hsqrt]
    exact hplane_sq
  exact (sq_le_sq₀ (norm_nonneg _) hright_nonneg).mp hsquares

theorem continuous_planeToPair : Continuous planeToPair := by
  unfold planeToPair
  fun_prop

/-- The coordinate map used to transport the product witness is smooth.
This is stated explicitly because N0's closed-grid selector needs a literal
`C²` certificate for the transported forward map, rather than merely the
continuity used by the ownership argument. -/
theorem contDiff_planeToPair : ContDiff ℝ 2 planeToPair := by
  unfold planeToPair
  exact ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).contDiff).prodMk
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).contDiff)

/-- The inverse coordinate transport is also smooth.  The componentwise proof
avoids treating a coordinate identification as an opaque measurable choice. -/
theorem contDiff_pairToPlane : ContDiff ℝ 2 pairToPlane := by
  unfold pairToPlane
  apply ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff).comp
  apply contDiff_pi'
  intro i
  fin_cases i
  · simpa using (contDiff_fst : ContDiff ℝ 2 (fun z : ℝ × ℝ => z.1))
  · simpa using (contDiff_snd : ContDiff ℝ 2 (fun z : ℝ × ℝ => z.2))

def periodicPlaneForward (x : Plane) : Plane := pairToPlane (periodicMixedForward (planeToPair x))

/-- The transported periodic residual has the literal chain-rule derivative
in the actual Euclidean NSR-S ambient.  This is the bridge which lets later
normal-Gram and Cramer arguments consume the product witness's explicit
derivative without treating the product max norm as Euclidean. -/
theorem hasFDerivAt_periodicPlaneForward (x : Plane) :
    HasFDerivAt periodicPlaneForward
      (pairToPlaneLinear.comp
        ((periodicMixedForwardDerivative (planeToPair x)).comp planeToPairLinear)) x := by
  have hpre : HasFDerivAt planeToPair planeToPairLinear x := by
    have hfun : planeToPair = planeToPairLinear := by
      funext y
      exact (planeToPairLinear_apply y).symm
    simpa only [hfun] using planeToPairLinear.hasFDerivAt
  have hmiddle : HasFDerivAt periodicMixedForward
      (periodicMixedForwardDerivative (planeToPair x)) (planeToPair x) :=
    hasFDerivAt_periodicMixedForward (planeToPair x)
  have hpost : HasFDerivAt pairToPlane pairToPlaneLinear
      (periodicMixedForward (planeToPair x)) := by
    have hfun : pairToPlane = pairToPlaneLinear := by
      funext y
      exact (pairToPlaneLinear_apply y).symm
    simpa only [hfun] using pairToPlaneLinear.hasFDerivAt
  exact hpost.comp x (hmiddle.comp x hpre)

/-- At every isolated periodic branch, the actual Euclidean derivative keeps
a uniform lower metric scale.  The factor `sqrt 2` is exactly the recorded
product-to-Euclidean norm comparison; it is not an unproved coordinate
isometry.  This is the native quantitative input required before the live
Cramer and normal-Gram factors can be bounded uniformly. -/
theorem inv_sqrt_two_norm_le_periodicPlaneDerivative_at_isolatedPoint
    (n : ℤ) (u : Plane) :
    (Real.sqrt 2)⁻¹ * ‖u‖ ≤
      ‖(pairToPlaneLinear.comp
        ((periodicMixedForwardDerivative (periodicIsolatedPoint n)).comp planeToPairLinear)) u‖ := by
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have htransport : ‖u‖ ≤ Real.sqrt 2 * ‖planeToPair u‖ := by
    have h := norm_pairToPlane_le_sqrt_two_prod_norm (planeToPair u)
    simpa only [pairToPlane_planeToPair] using h
  have hinv : (Real.sqrt 2)⁻¹ * ‖u‖ ≤ ‖planeToPair u‖ := by
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hsqrt]
    simpa only [mul_comm] using htransport
  have hraw : ‖planeToPair u‖ ≤
      ‖periodicMixedForwardDerivative (periodicIsolatedPoint n) (planeToPair u)‖ :=
    norm_le_periodicMixedForwardDerivative_at_isolatedPoint n (planeToPair u)
  have houtput : ‖periodicMixedForwardDerivative (periodicIsolatedPoint n) (planeToPair u)‖ ≤
      ‖pairToPlane (periodicMixedForwardDerivative (periodicIsolatedPoint n) (planeToPair u))‖ :=
    prod_norm_le_norm_pairToPlane _
  calc
    (Real.sqrt 2)⁻¹ * ‖u‖ ≤ ‖planeToPair u‖ := hinv
    _ ≤ ‖periodicMixedForwardDerivative (periodicIsolatedPoint n) (planeToPair u)‖ := hraw
    _ ≤ ‖pairToPlane (periodicMixedForwardDerivative (periodicIsolatedPoint n) (planeToPair u))‖ := houtput
    _ = ‖(pairToPlaneLinear.comp
        ((periodicMixedForwardDerivative (periodicIsolatedPoint n)).comp planeToPairLinear)) u‖ := by
      congr 1
      simp only [ContinuousLinearMap.comp_apply, planeToPairLinear_apply, pairToPlaneLinear_apply]

/-- The preceding chain-rule certificate identifies the literal `fderiv`, so
subsequent rank arguments do not reason about a parallel hand-written
Jacobian. -/
theorem fderiv_periodicPlaneForward (x : Plane) :
    fderiv ℝ periodicPlaneForward x =
      pairToPlaneLinear.comp
        ((periodicMixedForwardDerivative (planeToPair x)).comp planeToPairLinear) :=
  (hasFDerivAt_periodicPlaneForward x).fderiv

/-- Every isolated branch of the transported periodic residual is genuinely
full rank in the NSR-S Euclidean ambient.  This turns the uniform metric
estimate into an injectivity statement for the *actual* derivative, while
leaving the later Borel-pivot/Cramer mass estimate as a distinct task. -/
theorem fderiv_periodicPlaneForward_injective_at_isolatedPoint (n : ℤ) :
    Function.Injective
      (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))) := by
  rw [fderiv_periodicPlaneForward]
  intro u v huv
  let D : Plane →L[ℝ] Plane :=
    pairToPlaneLinear.comp
      ((periodicMixedForwardDerivative (periodicIsolatedPoint n)).comp planeToPairLinear)
  have hsub : D (u - v) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr huv
  have hmetric := inv_sqrt_two_norm_le_periodicPlaneDerivative_at_isolatedPoint n (u - v)
  change (Real.sqrt 2)⁻¹ * ‖u - v‖ ≤ ‖D (u - v)‖ at hmetric
  rw [hsub, norm_zero] at hmetric
  have hsqrt_inv : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (by positivity)
  have hnorm : ‖u - v‖ = 0 := by
    nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- The same literal derivative is surjective at every isolated root because
the transported source and residual spaces are both the two-dimensional
Euclidean `Plane`.  This is the F-side full-rank fact needed by any future
normal-space or pivot-cardinality reduction. -/
theorem fderiv_periodicPlaneForward_range_eq_top_at_isolatedPoint (n : ℤ) :
    (fderiv ℝ periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))).toLinearMap.range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  exact LinearMap.surjective_of_injective
    (fderiv_periodicPlaneForward_injective_at_isolatedPoint n)

/-- An isolated periodic branch has full output rank, hence its frozen
derivative-range fibre loses no information even before a local chart is
chosen.  The non-full-rank sheet is intentionally not folded into this
special case. -/
theorem hasLocalProjectedFibreCompatibility_periodicPlaneForward_at_isolatedPoint
    (n : ℤ) :
    HasLocalProjectedFibreCompatibility periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n)) := by
  apply hasLocalProjectedFibreCompatibility_of_fderiv_range_eq_top
  exact fderiv_periodicPlaneForward_range_eq_top_at_isolatedPoint n

/-- The full-rank isolated branches have intrinsic normal dimension two,
derived from the literal derivative range rather than attached as a stratum
label. -/
theorem finrank_periodicPlaneForward_normalSpace_at_isolatedPoint (n : ℤ) :
    Module.finrank ℝ
      (submersionNormalSpace periodicPlaneForward (pairToPlane (periodicIsolatedPoint n))) = 2 := by
  unfold submersionNormalSpace
  rw [finrank_canonicalNormalSpace_eq_finrank_codomain]
  · exact finrank_euclideanSpace_fin
  · exact fderiv_periodicPlaneForward_range_eq_top_at_isolatedPoint n

/-- Full intrinsic normal dimension forces the Borel pivot at an isolated
root to use both residual coordinates.  The statement is about the actual
finite pivot partition used by the live Cramer scale, not a preferred
coordinate minor. -/
theorem periodicIsolated_mem_normalPivotCell_univ (n : ℤ) :
    pairToPlane (periodicIsolatedPoint n) ∈ normalPivotCell periodicPlaneForward Finset.univ := by
  have hcover : pairToPlane (periodicIsolatedPoint n) ∈
      ⋃ I : Finset (Fin 2), normalPivotCell periodicPlaneForward I := by
    rw [iUnion_normalPivotCell_eq_univ]
    exact Set.mem_univ _
  rcases Set.mem_iUnion.mp hcover with ⟨I, hI⟩
  have hcard : Fintype.card {i : Fin 2 // i ∈ I} = 2 :=
    pivotCard_eq_of_normalFinrank_eq periodicPlaneForward I
      (pairToPlane (periodicIsolatedPoint n)) hI
      (finrank_periodicPlaneForward_normalSpace_at_isolatedPoint n)
  have hcard' : I.card = 2 := by
    simpa only [Fintype.card_coe] using hcard
  have hfull : I = Finset.univ := (I.card_eq_iff_eq_univ).mp (by simpa using hcard')
  simpa only [hfull] using hI

/-- At an isolated root the derivative-defined normal space is literally the
whole Euclidean source plane.  This exposes the full-rank case to the live
pivot construction without inserting a separate normal-space assumption. -/
theorem periodicPlaneForward_normalSpace_eq_top_at_isolatedPoint (n : ℤ) :
    submersionNormalSpace periodicPlaneForward (pairToPlane (periodicIsolatedPoint n)) = ⊤ := by
  unfold submersionNormalSpace VPSP.P1FiniteDimensionalSubmersionNormal.canonicalNormalSpace
  have hker : (fderiv ℝ periodicPlaneForward
      (pairToPlane (periodicIsolatedPoint n))).toLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fderiv_periodicPlaneForward_injective_at_isolatedPoint n)
  rw [hker, Submodule.bot_orthogonal_eq_top]

/-- The selected full pivot is an orthonormal basis of the actual plane at
every isolated root.  This is the precise frame fact needed for the upcoming
operator-to-entry Cramer estimate. -/
theorem periodicIsolated_fullPivotFrame_orthonormal (n : ℤ) :
    Orthonormal ℝ
      (pivotNormalFrame periodicPlaneForward Finset.univ
        (pairToPlane (periodicIsolatedPoint n))) :=
  pivotNormalFrame_orthonormal_on_cell periodicPlaneForward Finset.univ
    (pairToPlane (periodicIsolatedPoint n)) (periodicIsolated_mem_normalPivotCell_univ n)

theorem span_periodicIsolated_fullPivotFrame_eq_top (n : ℤ) :
    Submodule.span ℝ
      (Set.range (pivotNormalFrame periodicPlaneForward Finset.univ
        (pairToPlane (periodicIsolatedPoint n)))) = ⊤ := by
  rw [span_pivotNormalFrame_eq_submersionNormalSpace_on_cell periodicPlaneForward Finset.univ
    (pairToPlane (periodicIsolatedPoint n)) (periodicIsolated_mem_normalPivotCell_univ n)]
  exact periodicPlaneForward_normalSpace_eq_top_at_isolatedPoint n

def periodicPlaneTarget : Plane := pairToPlane (0, 0)

/-- The transported periodic mixed-codimension forward map is `C²`.
This is the positive witness's concrete entry certificate for N0; it is not a
generic smoothness assumption placed on an abstract skeleton. -/
theorem contDiff_periodicPlaneForward : ContDiff ℝ 2 periodicPlaneForward := by
  unfold periodicPlaneForward periodicMixedForward
  have hfst : ContDiff ℝ 2 (fun z : ℝ × ℝ => z.1) := contDiff_fst
  have hsnd : ContDiff ℝ 2 (fun z : ℝ × ℝ => z.2) := contDiff_snd
  have hsin : ContDiff ℝ 2 (fun z : ℝ × ℝ => Real.sin (Real.pi * z.1)) := by
    simpa using ((contDiff_const.mul hfst).sin)
  have hbase : ContDiff ℝ 2 (fun z : ℝ × ℝ =>
      (z.2 * Real.sin (Real.pi * z.1), z.2 * (z.2 - 1))) :=
    (hsnd.mul hsin).prodMk (hsnd.mul (hsnd.sub contDiff_const))
  exact contDiff_pairToPlane.comp (hbase.comp contDiff_planeToPair)

def periodicPlaneStratum : Sum Unit ℤ → Set Plane
  | Sum.inl _ => {x | (planeToPair x).2 = 0}
  | Sum.inr n => {pairToPlane (periodicIsolatedPoint n)}

theorem periodicPlaneForward_eq_target_iff (x : Plane) :
    periodicPlaneForward x = periodicPlaneTarget ↔
      (planeToPair x).2 = 0 ∨ ∃ n : ℤ, planeToPair x = periodicIsolatedPoint n := by
  unfold periodicPlaneForward periodicPlaneTarget
  rw [← pairToPlane_planeToPair x, pairToPlane_injective.eq_iff]
  exact periodicMixedForward_eq_zero_iff (planeToPair x)

theorem measurable_periodicPlaneStratum (a : Sum Unit ℤ) :
    MeasurableSet (periodicPlaneStratum a) := by
  cases a with
  | inl _ =>
      change MeasurableSet ((fun x : Plane => (planeToPair x).2) ⁻¹' {0})
      exact isClosed_singleton.measurableSet.preimage
        ((continuous_snd.comp continuous_planeToPair).measurable)
  | inr n =>
      simpa only [periodicPlaneStratum] using
        (isClosed_singleton.measurableSet : MeasurableSet {pairToPlane (periodicIsolatedPoint n)})

theorem pairwiseDisjoint_periodicPlaneStratum : ∀ ⦃a b : Sum Unit ℤ⦄, a ≠ b →
    Disjoint (periodicPlaneStratum a) (periodicPlaneStratum b) := by
  intro a b hab
  cases a with
  | inl _ =>
      cases b with
      | inl _ => exact False.elim (hab rfl)
      | inr n =>
          refine Set.disjoint_left.2 ?_
          intro x hx_sheet hx_point
          change (planeToPair x).2 = 0 at hx_sheet
          change x = pairToPlane (periodicIsolatedPoint n) at hx_point
          have hpair := congrArg planeToPair hx_point
          rw [planeToPair_pairToPlane] at hpair
          dsimp [periodicIsolatedPoint] at hpair
          linarith [congrArg Prod.snd hpair]
  | inr n =>
      cases b with
      | inl _ =>
          refine Set.disjoint_left.2 ?_
          intro x hx_n hx_sheet
          change x = pairToPlane (periodicIsolatedPoint n) at hx_n
          change (planeToPair x).2 = 0 at hx_sheet
          have hpair := congrArg planeToPair hx_n
          rw [planeToPair_pairToPlane] at hpair
          dsimp [periodicIsolatedPoint] at hpair
          linarith [congrArg Prod.snd hpair]
      | inr m =>
          refine Set.disjoint_left.2 ?_
          intro x hx_n hx_m
          change x = pairToPlane (periodicIsolatedPoint n) at hx_n
          change x = pairToPlane (periodicIsolatedPoint m) at hx_m
          have heq : pairToPlane (periodicIsolatedPoint n) = pairToPlane (periodicIsolatedPoint m) :=
            hx_n.symm.trans hx_m
          have hpair := congrArg planeToPair heq
          rw [planeToPair_pairToPlane, planeToPair_pairToPlane] at hpair
          exact hab (by simpa using periodicIsolatedPoint_injective hpair)

def periodicNSRSSkeleton : NSRSFibreSkeleton 2 2 (Sum Unit ℤ) where
  forward := periodicPlaneForward
  target := periodicPlaneTarget
  stratum := periodicPlaneStratum
  stratum_measurable := measurable_periodicPlaneStratum
  strata_pairwise_disjoint := pairwiseDisjoint_periodicPlaneStratum
  fibre_eq_iUnion := by
    ext x
    rw [Set.mem_setOf_eq, periodicPlaneForward_eq_target_iff]
    simp only [Set.mem_iUnion]
    constructor
    · rintro (hy | ⟨n, hn⟩)
      · exact ⟨Sum.inl (), hy⟩
      · refine ⟨Sum.inr n, ?_⟩
        change x = pairToPlane (periodicIsolatedPoint n)
        rw [← pairToPlane_planeToPair x]
        exact congrArg pairToPlane hn
    · rintro ⟨a, ha⟩
      cases a with
      | inl _ => exact Or.inl ha
      | inr n =>
          change x = pairToPlane (periodicIsolatedPoint n) at ha
          right
          refine ⟨n, ?_⟩
          rw [← planeToPair_pairToPlane (periodicIsolatedPoint n)]
          exact congrArg planeToPair ha

theorem periodicNSRSSkeleton_hasLocalStratumOwnership :
    HasLocalStratumOwnership periodicNSRSSkeleton := by
  intro alpha x hx
  cases alpha with
  | inl _ =>
      refine ⟨{z : Plane | |(planeToPair z).2| < 1 / 2}, ?_, ?_⟩
      · apply (isOpen_lt ((continuous_snd.comp continuous_planeToPair).abs) continuous_const).mem_nhds
        change |(planeToPair x).2| < 1 / 2
        change (planeToPair x).2 = 0 at hx
        simp [hx]
      · intro z hz
        change |(planeToPair z).2| < 1 / 2 at hz
        constructor
        · intro htarget
          change periodicPlaneForward z = periodicPlaneTarget at htarget
          rw [periodicPlaneForward_eq_target_iff] at htarget
          rcases htarget with hy | ⟨n, hn⟩
          · exact hy
          · have hyone : (planeToPair z).2 = 1 := by rw [hn]; rfl
            rw [hyone] at hz
            norm_num at hz
        · intro hsheet
          change periodicPlaneForward z = periodicPlaneTarget
          exact (periodicPlaneForward_eq_target_iff z).2 (Or.inl hsheet)
  | inr n =>
      let U : Set Plane := {z : Plane |
        |(planeToPair z).1 - (n : ℝ)| < 1 / 2 ∧ |(planeToPair z).2 - 1| < 1 / 2}
      refine ⟨U, ?_, ?_⟩
      · apply ((isOpen_lt ((continuous_fst.comp continuous_planeToPair).sub continuous_const).abs
            continuous_const).inter
          (isOpen_lt ((continuous_snd.comp continuous_planeToPair).sub continuous_const).abs
            continuous_const)).mem_nhds
        change |(planeToPair x).1 - (n : ℝ)| < 1 / 2 ∧ |(planeToPair x).2 - 1| < 1 / 2
        change x = pairToPlane (periodicIsolatedPoint n) at hx
        rw [hx, planeToPair_pairToPlane]
        simp [periodicIsolatedPoint]
      · intro z hz
        change |(planeToPair z).1 - (n : ℝ)| < 1 / 2 ∧ |(planeToPair z).2 - 1| < 1 / 2 at hz
        constructor
        · intro htarget
          change periodicPlaneForward z = periodicPlaneTarget at htarget
          rw [periodicPlaneForward_eq_target_iff] at htarget
          rcases htarget with hy | ⟨m, hm⟩
          · rw [hy] at hz
            norm_num at hz
          · have hmn_abs : |(m : ℝ) - (n : ℝ)| < 1 / 2 := by
              rw [hm] at hz
              simpa [periodicIsolatedPoint] using hz.1
            have hmn : m = n := by
              by_contra hne
              have hnat : 1 ≤ (m - n).natAbs :=
                Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne))
              have hcast : (1 : ℝ) ≤ ((m - n).natAbs : ℝ) := by exact_mod_cast hnat
              have hbound : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
                calc
                  (1 : ℝ) ≤ ((m - n).natAbs : ℝ) := hcast
                  _ = |((m - n : ℤ) : ℝ)| := by
                    calc
                      ((m - n).natAbs : ℝ) = ((|(m - n)| : ℤ) : ℝ) :=
                        Nat.cast_natAbs (α := ℝ) (m - n)
                      _ = |((m - n : ℤ) : ℝ)| := Int.cast_abs
                  _ = |(m : ℝ) - (n : ℝ)| := by rw [Int.cast_sub]
              linarith
            change z = pairToPlane (periodicIsolatedPoint n)
            rw [← pairToPlane_planeToPair z, hm, hmn]
        · intro hpoint
          change z = pairToPlane (periodicIsolatedPoint n) at hpoint
          change periodicPlaneForward z = periodicPlaneTarget
          exact (periodicPlaneForward_eq_target_iff z).2 (Or.inr ⟨n, by
            rw [← planeToPair_pairToPlane (periodicIsolatedPoint n)]
            exact congrArg planeToPair hpoint⟩)

abbrev Line := NSRSAmbient 1

def lineToScalar (x : Line) : ℝ := (EuclideanSpace.equiv (Fin 1) ℝ x) 0

def scalarToLine (x : ℝ) : Line := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![x]

theorem lineToScalar_scalarToLine (x : ℝ) : lineToScalar (scalarToLine x) = x := by
  simp [lineToScalar, scalarToLine]

theorem scalarToLine_injective : Function.Injective scalarToLine := by
  intro x y hxy
  simpa only [lineToScalar_scalarToLine] using congrArg lineToScalar hxy

def nonperiodicPlaneForward (x : Plane) : Line :=
  scalarToLine (nonperiodicSheetForward (planeToPair x))

def nonperiodicPlaneTarget : Line := scalarToLine 0

def nonperiodicPlaneStratum (_ : Unit) : Set Plane := {x | (planeToPair x).2 = 0}

theorem nonperiodicPlaneForward_eq_target_iff (x : Plane) :
    nonperiodicPlaneForward x = nonperiodicPlaneTarget ↔ (planeToPair x).2 = 0 := by
  unfold nonperiodicPlaneForward nonperiodicPlaneTarget
  rw [scalarToLine_injective.eq_iff]
  exact nonperiodicSheetForward_zero_fibre (planeToPair x)

theorem measurable_nonperiodicPlaneStratum (u : Unit) :
    MeasurableSet (nonperiodicPlaneStratum u) := by
  change MeasurableSet ((fun x : Plane => (planeToPair x).2) ⁻¹' {0})
  exact isClosed_singleton.measurableSet.preimage
    ((continuous_snd.comp continuous_planeToPair).measurable)

def nonperiodicNSRSSkeleton : NSRSFibreSkeleton 2 1 Unit where
  forward := nonperiodicPlaneForward
  target := nonperiodicPlaneTarget
  stratum := nonperiodicPlaneStratum
  stratum_measurable := measurable_nonperiodicPlaneStratum
  strata_pairwise_disjoint := by
    intro a b hab
    exact False.elim (hab (Subsingleton.elim _ _))
  fibre_eq_iUnion := by
    ext x
    rw [Set.mem_setOf_eq, nonperiodicPlaneForward_eq_target_iff]
    simp [nonperiodicPlaneStratum]

theorem nonperiodicNSRSSkeleton_hasLocalStratumOwnership :
    HasLocalStratumOwnership nonperiodicNSRSSkeleton := by
  intro alpha x hx
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  intro z hz
  change nonperiodicPlaneForward z = nonperiodicPlaneTarget ↔ z ∈ nonperiodicPlaneStratum alpha
  rw [nonperiodicPlaneForward_eq_target_iff]
  rfl

end

end VPSP.P2NSRSPositiveWitnessOwnership

#print axioms VPSP.P2NSRSPositiveWitnessOwnership.periodicNSRSSkeleton_hasLocalStratumOwnership
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.nonperiodicNSRSSkeleton_hasLocalStratumOwnership
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.hasFDerivAt_periodicPlaneForward
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.inv_sqrt_two_norm_le_periodicPlaneDerivative_at_isolatedPoint
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.fderiv_periodicPlaneForward_injective_at_isolatedPoint
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.fderiv_periodicPlaneForward_range_eq_top_at_isolatedPoint
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.hasLocalProjectedFibreCompatibility_periodicPlaneForward_at_isolatedPoint
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.finrank_periodicPlaneForward_normalSpace_at_isolatedPoint
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.periodicIsolated_mem_normalPivotCell_univ
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.periodicPlaneForward_normalSpace_eq_top_at_isolatedPoint
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.periodicIsolated_fullPivotFrame_orthonormal
#print axioms VPSP.P2NSRSPositiveWitnessOwnership.span_periodicIsolated_fullPivotFrame_eq_top
