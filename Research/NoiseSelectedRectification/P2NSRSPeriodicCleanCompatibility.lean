import Research.NoiseSelectedRectification.P2NSRSPeriodicSheetDerivative
import Research.NoiseSelectedRectification.P2NSRSCleanStratumCompatibility

/-!
# Explicit clean-fibre compatibility for the periodic rank-one sheet

The generic NSR-S clean-stratum interface requires that the frozen
derivative-range residual recognize the *original* fibre locally.  That is
automatic at full output rank, but the periodic positive witness has a
rank-one sheet.  This file proves the missing implication from its literal
geometry: near `(s, 0)`, orthogonality to the frozen derivative image forces
the second coordinate to vanish.  No coarea or posterior theorem is used.
-/

namespace VPSP.P2NSRSPeriodicCleanCompatibility

open Filter Set Topology
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1ProjectedFibreCompatibility
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPeriodicSheetDerivative
open VPSP.P2NSRSPositiveWitnessOwnership

noncomputable section

/-- A literal neighbourhood where the second residual factor is bounded away
from zero.  It is defined in transported Euclidean coordinates, so the
argument does not silently identify the product max norm with the ambient
Euclidean norm. -/
def periodicSheetCompatibilityNeighborhood (s : ℝ) : Set Plane :=
  {z | |(planeToPair z).2| < 1 / 4 ∧
    |Real.sin (Real.pi * (planeToPair z).1) - Real.sin (Real.pi * s)| < 1 / 4}

theorem periodicSheetCompatibilityNeighborhood_mem_nhds (s : ℝ) :
    periodicSheetCompatibilityNeighborhood s ∈ 𝓝 (pairToPlane (periodicSheetPoint s)) := by
  let q : Plane → ℝ × ℝ := fun z =>
    (|(planeToPair z).2|,
      |Real.sin (Real.pi * (planeToPair z).1) - Real.sin (Real.pi * s)|)
  have hcont : Continuous q := by
    dsimp [q]
    fun_prop
  have hzero : q (pairToPlane (periodicSheetPoint s)) = ((0 : ℝ), (0 : ℝ)) := by
    dsimp [q]
    rw [planeToPair_pairToPlane]
    simp [periodicSheetPoint]
  have hopen : IsOpen (Set.Iio (1 / 4 : ℝ) ×ˢ Set.Iio (1 / 4 : ℝ)) :=
    isOpen_Iio.prod isOpen_Iio
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ Set.Iio (1 / 4 : ℝ) ×ˢ Set.Iio (1 / 4 : ℝ) := by
    norm_num
  change q ⁻¹' (Set.Iio (1 / 4 : ℝ) ×ˢ Set.Iio (1 / 4 : ℝ)) ∈
    𝓝 (pairToPlane (periodicSheetPoint s))
  apply (hopen.preimage hcont).mem_nhds
  change q (pairToPlane (periodicSheetPoint s)) ∈
    (Set.Iio (1 / 4 : ℝ) ×ˢ Set.Iio (1 / 4 : ℝ))
  rw [hzero]
  exact hmem

/-- The scalar equation imposed by the frozen rank-one derivative image.
This is the exact algebraic bridge from the projected residual to the
physical sheet coordinate. -/
theorem periodicPlaneForward_inner_normal_image (s : ℝ) (z : Plane) :
    inner ℝ (pairToPlane (Real.sin (Real.pi * s), -1)) (periodicPlaneForward z) =
      (planeToPair z).2 *
        (Real.sin (Real.pi * (planeToPair z).1) * Real.sin (Real.pi * s) -
          (planeToPair z).2 + 1) := by
  change inner ℝ (WithLp.toLp 2 ![Real.sin (Real.pi * s), -1])
    (WithLp.toLp 2 ![(periodicMixedForward (planeToPair z)).1,
      (periodicMixedForward (planeToPair z)).2]) = _
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, periodicMixedForward]
  ring

/-- On the explicit neighbourhood of a periodic sheet point, equality of the
frozen derivative-range residual entails equality of the actual residual.
Thus this rank-one sheet has the local compatibility required by the generic
clean-stratum interface; it is not admitted through a full-rank shortcut. -/
theorem hasLocalProjectedFibreCompatibility_periodicPlaneForward_on_sheet (s : ℝ) :
    HasLocalProjectedFibreCompatibility periodicPlaneForward
      (pairToPlane (periodicSheetPoint s)) := by
  refine ⟨periodicSheetCompatibilityNeighborhood s,
    periodicSheetCompatibilityNeighborhood_mem_nhds s, ?_⟩
  intro z hz hproj
  have hxzero : periodicPlaneForward (pairToPlane (periodicSheetPoint s)) = 0 := by
    change pairToPlane (periodicMixedForward (periodicSheetPoint s)) = 0
    rw [periodicMixedForward_sheetPoint]
    simp [pairToPlane]
  change derivativeRangeProjection
      (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)))
      (periodicPlaneForward z) = derivativeRangeProjection
      (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)))
      (periodicPlaneForward (pairToPlane (periodicSheetPoint s))) at hproj
  rw [hxzero] at hproj
  have hproj0 : derivativeRangeProjection
      (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s)))
      (periodicPlaneForward z) = 0 := by
    calc
      _ = derivativeRangeProjection
          (fderiv ℝ periodicPlaneForward (pairToPlane (periodicSheetPoint s))) 0 := hproj
      _ = 0 := by simp
  have hperp : periodicPlaneForward z ∈
      (fderiv ℝ periodicPlaneForward
        (pairToPlane (periodicSheetPoint s))).toLinearMap.rangeᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hproj0
  rw [fderiv_periodicPlaneForward_range_eq_normal_image_on_sheet s] at hperp
  have hinter : inner ℝ (pairToPlane (Real.sin (Real.pi * s), -1))
      (periodicPlaneForward z) = 0 :=
    (Submodule.mem_orthogonal _ _).mp hperp _ (Submodule.mem_span_singleton_self _)
  rcases hz with ⟨hylt, hxlt⟩
  let x : ℝ := (planeToPair z).1
  let y : ℝ := (planeToPair z).2
  have hprodabs : |(Real.sin (Real.pi * x) - Real.sin (Real.pi * s)) *
      Real.sin (Real.pi * s)| < 1 / 4 := by
    calc
      |(Real.sin (Real.pi * x) - Real.sin (Real.pi * s)) * Real.sin (Real.pi * s)| =
          |Real.sin (Real.pi * x) - Real.sin (Real.pi * s)| * |Real.sin (Real.pi * s)| :=
        abs_mul _ _
      _ ≤ |Real.sin (Real.pi * x) - Real.sin (Real.pi * s)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |Real.sin (Real.pi * x) - Real.sin (Real.pi * s)| := by ring
      _ < 1 / 4 := by simpa [x] using hxlt
  have hprod_low : -(1 / 4 : ℝ) <
      (Real.sin (Real.pi * x) - Real.sin (Real.pi * s)) * Real.sin (Real.pi * s) :=
    (abs_lt.mp hprodabs).1
  have hterm : 1 / 2 <
      Real.sin (Real.pi * x) * Real.sin (Real.pi * s) - y + 1 := by
    have hsq : 0 ≤ Real.sin (Real.pi * s) ^ 2 := sq_nonneg _
    have hyupper : y < 1 / 4 := (abs_lt.mp hylt).2
    calc
      Real.sin (Real.pi * x) * Real.sin (Real.pi * s) - y + 1 =
          (Real.sin (Real.pi * x) - Real.sin (Real.pi * s)) * Real.sin (Real.pi * s) +
            Real.sin (Real.pi * s) ^ 2 - y + 1 := by ring
      _ > 1 / 2 := by linarith
  rw [periodicPlaneForward_inner_normal_image s z] at hinter
  have hterm' : 0 < Real.sin (Real.pi * (planeToPair z).1) * Real.sin (Real.pi * s) -
      (planeToPair z).2 + 1 := by
    have : 0 < Real.sin (Real.pi * x) * Real.sin (Real.pi * s) - y + 1 := by linarith
    simpa [x, y] using this
  have hyzero : y = 0 := (mul_eq_zero.mp hinter).resolve_right (ne_of_gt hterm')
  change periodicPlaneForward z = periodicPlaneForward (pairToPlane (periodicSheetPoint s))
  rw [hxzero]
  change pairToPlane (periodicMixedForward (planeToPair z)) = 0
  simp [periodicMixedForward, hyzero, y]
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [pairToPlane]

/-- The complete periodic mixed-codimension skeleton now satisfies the N0
clean-stratum interface.  The sheet branch uses the explicit rank-one proof
above; the isolated branches use their separately proved full-output-rank
compatibility. -/
theorem periodicNSRSSkeleton_hasCleanStratumCompatibility :
    HasCleanStratumCompatibility periodicNSRSSkeleton := by
  refine ⟨contDiff_periodicPlaneForward, ?_⟩
  intro alpha x hx
  cases alpha with
  | inl _ =>
      change (planeToPair x).2 = 0 at hx
      let s : ℝ := (planeToPair x).1
      have hrepr : x = pairToPlane (periodicSheetPoint s) := by
        rw [← pairToPlane_planeToPair x]
        apply congrArg pairToPlane
        apply Prod.ext
        · rfl
        · simpa [periodicSheetPoint, s] using hx
      rw [hrepr]
      exact hasLocalProjectedFibreCompatibility_periodicPlaneForward_on_sheet s
  | inr n =>
      change x = pairToPlane (periodicIsolatedPoint n) at hx
      rw [hx]
      exact hasLocalProjectedFibreCompatibility_periodicPlaneForward_at_isolatedPoint n

end

end VPSP.P2NSRSPeriodicCleanCompatibility

#print axioms VPSP.P2NSRSPeriodicCleanCompatibility.periodicSheetCompatibilityNeighborhood_mem_nhds
#print axioms VPSP.P2NSRSPeriodicCleanCompatibility.periodicPlaneForward_inner_normal_image
#print axioms VPSP.P2NSRSPeriodicCleanCompatibility.hasLocalProjectedFibreCompatibility_periodicPlaneForward_on_sheet
#print axioms VPSP.P2NSRSPeriodicCleanCompatibility.periodicNSRSSkeleton_hasCleanStratumCompatibility
