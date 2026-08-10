import Research.NoiseSelectedRectification.P2NSRSEuclideanInverseRegularity
import Research.NoiseSelectedRectification.P1FiniteDimensionalTubeJacobian

/-!
# Square change of variables for the metric-coherent NSR-S inverse

The Euclidean local inverse has domain `WithLp 2 (range × kernel)`, whereas
Mathlib's square COV theorem is stated for one ambient type.  We therefore
pull the owned Euclidean cell back through the *actual base derivative
equivalence*, and apply COV to `Xi ∘ DΦₓ` on ambient space.  This keeps the
non-unit normal volume factor visible in the derivative instead of pretending
that the product target and physical space are definitionally identical.

This remains an ambient COV theorem.  It does not turn the full determinant
into a fixed-level Hausdorff density; that is the separate A3/A4 node.
-/

namespace VPSP.P2NSRSEuclideanInverseCOV

open MeasureTheory Set
open VPSP.P1FiniteDimensionalTubeJacobian
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSEuclideanInverseRegularity

noncomputable section

/-- An owned Euclidean inverse cell has an exact square COV identity after
being pulled back by the genuine Euclidean rank-selected derivative at its
base point.  The map being differentiated is literally
`Xi ∘ DΦₓ`; its determinant is not simplified or frozen. -/
theorem integralOn_euclideanLocalInverse_image_eq_integralOn_actualDerivative
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (x : NSRSAmbient d)
    (C : Set (WithLp 2
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)))
    (hC : MeasurableSet C)
    (htarget : C ⊆ (euclideanRankSelectedProductChart data.forward
      (hclean.1.of_le (by norm_num)) x).target)
    (hagree : ∀ q ∈ C,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward
        (hclean.1.of_le (by norm_num)) x q =
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q)
    (hc1 : ∀ q ∈ C,
      ContDiffAt ℝ 1
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) q)
    (g : NSRSAmbient d → ℝ) :
    ∫ z in (euclideanRankSelectedProductCoordinateLocalInverse data.forward
      (hclean.1.of_le (by norm_num)) x) '' C, g z =
      ∫ w in (euclideanRankSelectedProductDerivativeEquiv data.forward
        (hclean.1.of_le (by norm_num)) x) ⁻¹' C,
        |(fderiv ℝ
          (fun v => euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x
            (euclideanRankSelectedProductDerivativeEquiv data.forward
              (hclean.1.of_le (by norm_num)) x v)) w).det| *
          g (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x
            (euclideanRankSelectedProductDerivativeEquiv data.forward
              (hclean.1.of_le (by norm_num)) x w)) := by
  let e := euclideanRankSelectedProductDerivativeEquiv data.forward
    (hclean.1.of_le (by norm_num)) x
  let Xi := euclideanRankSelectedProductCoordinateLocalInverse data.forward
    (hclean.1.of_le (by norm_num)) x
  let phi : NSRSAmbient d → NSRSAmbient d := fun w => Xi (e w)
  let S : Set (NSRSAmbient d) := e ⁻¹' C
  let chart := euclideanRankSelectedProductChart data.forward
    (hclean.1.of_le (by norm_num)) x
  have hXi_inj : Set.InjOn Xi C := by
    intro q hq q' hq' hEq
    have hqagree : Xi q = chart.symm q := by
      simpa [Xi, chart] using hagree q hq
    have hq'agree : Xi q' = chart.symm q' := by
      simpa [Xi, chart] using hagree q' hq'
    rw [hqagree, hq'agree] at hEq
    exact chart.symm.injOn (htarget hq) (htarget hq') hEq
  have hS : MeasurableSet S := by
    exact hC.preimage e.continuous.measurable
  have hphi_derivative : ∀ w ∈ S, HasFDerivWithinAt phi (fderiv ℝ phi w) S w := by
    intro w hw
    exact ((hc1 (e w) hw).comp w e.contDiff.contDiffAt).differentiableAt_one
      |>.hasFDerivAt.hasFDerivWithinAt
  have hphi_inj : Set.InjOn phi S := by
    intro w hw w' hw' hEq
    apply e.injective
    exact hXi_inj hw hw' hEq
  have himage : phi '' S = Xi '' C := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e w, hw, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨e.symm q, ?_, ?_⟩
      · change e (e.symm q) ∈ C
        simpa using hq
      · simp [phi]
  change ∫ z in Xi '' C, g z =
    ∫ w in S, |(fderiv ℝ phi w).det| * g (phi w)
  rw [← himage]
  exact integralOn_image_eq_integralOn_abs_det_fderiv_mul phi
    (fun w => fderiv ℝ phi w) S hS hphi_derivative hphi_inj g

/-- Under the canonical Borel structures on the finite-dimensional range and
kernel subspaces, every literal stratum point supplies a compact owned cell
on which the preceding ambient COV hypotheses hold simultaneously.  The
explicit canonical-structure boundary matters: an arbitrary user-provided
measurable structure is not silently identified with the Euclidean volume
structure used by COV. -/
theorem exists_compact_owned_euclideanLocalInverseCOVCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : VPSP.P2NSRSStratumOwnership.HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ K : NNReal, ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let C := Metric.closedBall q0 r
      IsCompact C ∧ MeasurableSet C ∧
      LipschitzOnWith K
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      (∀ q ∈ C,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q =
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm q ∧
        ContDiffAt ℝ 1
          (euclideanRankSelectedProductCoordinateLocalInverse data.forward
            (hclean.1.of_le (by norm_num)) x) q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x))) ∧
      ∀ g : NSRSAmbient d → ℝ,
        ∫ z in (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) '' C, g z =
          ∫ w in (euclideanRankSelectedProductDerivativeEquiv data.forward
            (hclean.1.of_le (by norm_num)) x) ⁻¹' C,
            |(fderiv ℝ
              (fun v => euclideanRankSelectedProductCoordinateLocalInverse data.forward
                (hclean.1.of_le (by norm_num)) x
                (euclideanRankSelectedProductDerivativeEquiv data.forward
                  (hclean.1.of_le (by norm_num)) x v)) w).det| *
              g (euclideanRankSelectedProductCoordinateLocalInverse data.forward
                (hclean.1.of_le (by norm_num)) x
                (euclideanRankSelectedProductDerivativeEquiv data.forward
                  (hclean.1.of_le (by norm_num)) x w)) := by
  rcases exists_compact_borel_lipschitz_c1_owned_euclideanLocalInverseCell
      data hclean howner alpha hx target_to_ambient with
    ⟨K, r, hr, hcompact, hmeas, hlip, htarget, hcell⟩
  refine ⟨K, r, hr, hcompact, hmeas, hlip, htarget, hcell, ?_⟩
  intro g
  exact integralOn_euclideanLocalInverse_image_eq_integralOn_actualDerivative
    data hclean x (Metric.closedBall
      (euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x) r) hmeas htarget
    (fun q hq => (hcell q hq).1)
    (fun q hq => (hcell q hq).2.1) g

end

end VPSP.P2NSRSEuclideanInverseCOV

#print axioms VPSP.P2NSRSEuclideanInverseCOV.integralOn_euclideanLocalInverse_image_eq_integralOn_actualDerivative
#print axioms VPSP.P2NSRSEuclideanInverseCOV.exists_compact_owned_euclideanLocalInverseCOVCell
