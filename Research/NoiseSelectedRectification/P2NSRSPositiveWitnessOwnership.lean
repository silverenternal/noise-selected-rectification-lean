import Research.NoiseSelectedRectification.P2NSRSStratumOwnership
import Research.NoiseSelectedRectification.P1PeriodicMixedCodimensionWitness
import Research.NoiseSelectedRectification.P2NonperiodicSheetGeometry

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

noncomputable section

abbrev Plane := NSRSAmbient 2

def planeToPair (x : Plane) : ℝ × ℝ :=
  ((EuclideanSpace.equiv (Fin 2) ℝ x) 0, (EuclideanSpace.equiv (Fin 2) ℝ x) 1)

def pairToPlane (x : ℝ × ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x.1, x.2]

theorem planeToPair_pairToPlane (x : ℝ × ℝ) : planeToPair (pairToPlane x) = x := by
  apply Prod.ext <;> simp [planeToPair, pairToPlane]

theorem pairToPlane_planeToPair (x : Plane) : pairToPlane (planeToPair x) = x := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [planeToPair, pairToPlane]

theorem pairToPlane_injective : Function.Injective pairToPlane := by
  intro x y hxy
  simpa only [planeToPair_pairToPlane] using congrArg planeToPair hxy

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
