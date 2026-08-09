import Research.NoiseSelectedRectification.P2NSRSInverseProductOwnership

/-!
# Fixed-level tangent slices of owned NSR-S inverse product cells

The target posterior concerns one distinguished fibre, so its Hausdorff
calculation must not be obtained by evaluating an a.e.-level coarea formula
at that target.  This module supplies the first fixed-level object instead:
the actual inverse IFT chart restricted to the zero residual coordinate.  On
a derived compact tangent ball it is Lipschitz and lands in the literal owned
stratum.  No area formula, tangent Jacobian, or Hausdorff identity is claimed
here; those are separate A2--A5 nodes in `P2_N1_FIXED_LEVEL_AREA_BLUEPRINT`.
-/

namespace VPSP.P2NSRSFixedLevelSlice

open Filter Set Topology
open scoped NNReal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSInverseProductOwnership

noncomputable section

/-- The actual inverse IFT chart with its residual/range coordinate frozen at
the selected base value.  This is a literal fixed-target slice, not a
measurable selector and not a new chart supplied by the skeleton. -/
def inverseTangentSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    NSRSAmbient d :=
  (rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x).symm
      ((rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x x).1, u)

/-- Every owned regular stratum point has a derived compact tangent cell on
which the fixed-target inverse slice is Borel-domain, Lipschitz, and takes
values in the literal stratum.  The chart validity and radius are inherited
from the one existing inverse-product cell. -/
theorem exists_compact_lipschitz_owned_inverseTangentSlice
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)] :
    ∃ K : ℝ≥0, ∃ rho : ℝ, 0 < rho ∧
      IsCompact (Metric.closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      MeasurableSet (Metric.closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      LipschitzOnWith K (inverseTangentSlice data hclean x)
        (Metric.closedBall
          (rankSelectedOrthogonalProductChart data.forward
            (hclean.1.of_le (by norm_num)) x x).2 rho) ∧
      ∀ u ∈ Metric.closedBall
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho,
        inverseTangentSlice data hclean x u ∈ data.stratum alpha := by
  rcases exists_compact_lipschitz_owned_inverseProductSubcell
    data hclean howner alpha hx with
    ⟨K, rho, hrho, htarget, hcompact, hmeas, hlip, hslice⟩
  let chart := rankSelectedOrthogonalProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  let tangentCell := Metric.closedBall (chart x).2 rho
  let productCell := Metric.closedBall (chart x).1 rho ×ˢ tangentCell
  have hmaps : Set.MapsTo (Prod.mk (chart x).1) tangentCell productCell := by
    intro u hu
    exact ⟨Metric.mem_closedBall_self hrho.le, hu⟩
  refine ⟨K, rho, hrho, isCompact_closedBall _ _, Metric.isClosed_closedBall.measurableSet,
    ?_, ?_⟩
  · have hcomp := hlip.comp (LipschitzWith.prodMk_left (chart x).1).lipschitzOnWith hmaps
    change LipschitzOnWith K (fun u => chart.symm ((chart x).1, u)) tangentCell
    simpa [Function.comp_def, chart, tangentCell, productCell] using hcomp
  · intro u hu
    have hq : ((chart x).1, u) ∈ productCell := hmaps hu
    have hs := hslice ((chart x).1, u) (by simpa [chart, tangentCell, productCell] using hq)
    change chart.symm ((chart x).1, u) ∈ data.stratum alpha
    apply hs.mpr
    rfl

end
end VPSP.P2NSRSFixedLevelSlice

#print axioms VPSP.P2NSRSFixedLevelSlice.exists_compact_lipschitz_owned_inverseTangentSlice
