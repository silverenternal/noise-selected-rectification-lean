import Research.NoiseSelectedRectification.P2NSRSFixedLevelSlice

/-!
# Tangential derivative annihilation on an owned frozen residual slice

This is the first kernel-checked A4 rank-stability atom.  A rank-selected
chart freezes a projected residual at a cell centre.  On an actually owned
fixed slice, however, the inverse slice maps a neighbourhood into the
*literal* original target fibre.  Differentiating that equality shows that
the true derivative kills every slice-tangent derivative.  It is not a
coarea formula and does not yet identify the full tangent kernel or compare
the frozen normal Gram with the intrinsic one.
-/

namespace VPSP.P2NSRSFrozenSliceKernel

open Filter Set Topology
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSFixedLevelSlice
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- The differential form of the elementary local principle used below.  If
`F ∘ tau` is locally a constant, then the true derivative kills the tangent
block of `tau`.  Keeping this statement independent of a chart prevents a
fixed projected residual from being confused with the original residual. -/
theorem fderiv_comp_eq_zero_of_eventuallyEq_const
    {E A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (F : A → B) (tau : E → A) (u : E) (b : B)
    (hforward : HasFDerivAt F (fderiv ℝ F (tau u)) (tau u))
    (htangent : HasFDerivAt tau (fderiv ℝ tau u) u)
    (hvalue : (fun v => F (tau v)) =ᶠ[𝓝 u] fun _ => b) :
    (fderiv ℝ F (tau u)).toLinearMap.comp (fderiv ℝ tau u).toLinearMap = 0 := by
  have hcomp : HasFDerivAt (fun v => F (tau v))
      ((fderiv ℝ F (tau u)).comp (fderiv ℝ tau u)) u := by
    exact hforward.comp u htangent
  have hconst : HasFDerivAt (𝕜 := ℝ) (fun _ : E => b) (0 : E →L[ℝ] B) u := by
    exact hasFDerivAt_const (𝕜 := ℝ) (E := E) (F := B) b u
  have hzero : HasFDerivAt (𝕜 := ℝ) (fun v => F (tau v)) (0 : E →L[ℝ] B) u := by
    exact hconst.congr_of_eventuallyEq hvalue
  have hderiv : (fderiv ℝ F (tau u)).comp (fderiv ℝ tau u) = 0 :=
    hcomp.unique hzero
  apply LinearMap.ext
  intro v
  have happly := congrArg (fun L : E →L[ℝ] B => L v) hderiv
  simpa using happly

/-- At the selected slice base, an owned local stratum makes the true forward
map locally constant along the slice.  Hence the base tangent block belongs
to the true `DF` kernel.  This is an F-side statement; no nonlinear coarea
formula or cellwise frozen-Jacobian replacement is being asserted. -/
theorem fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_of_eventually_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hlocal : ∀ᶠ v in 𝓝 u, inverseTangentSlice data hclean x v ∈ data.stratum alpha)
    (hforward : HasFDerivAt data.forward
      (fderiv ℝ data.forward (inverseTangentSlice data hclean x u))
      (inverseTangentSlice data hclean x u))
    (htangent : HasFDerivAt (inverseTangentSlice data hclean x)
      (fderiv ℝ (inverseTangentSlice data hclean x) u) u) :
    (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.comp
        (fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap = 0 := by
  have hvalue : (fun v => data.forward (inverseTangentSlice data hclean x v)) =ᶠ[𝓝 u]
      fun _ => data.target := by
    filter_upwards [hlocal] with v hv
    exact forward_eq_target_of_mem_stratum data alpha hv
  exact fderiv_comp_eq_zero_of_eventuallyEq_const data.forward
    (inverseTangentSlice data hclean x) u data.target hforward htangent hvalue

/-- Pointwise form of the preceding certificate: every derivative vector of
an owned fixed-level slice lies in the true derivative kernel.  This is the
exact inclusion which later combines with a persisting normal minor and
finite-dimensional rank-nullity; it does not assert that a frozen kernel is
already equal to the true one. -/
theorem fderiv_inverseTangentSlice_apply_mem_forward_ker_of_eventually_mem_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : NSRSAmbient d)
    (u : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)
    (hlocal : ∀ᶠ v in 𝓝 u, inverseTangentSlice data hclean x v ∈ data.stratum alpha)
    (hforward : HasFDerivAt data.forward
      (fderiv ℝ data.forward (inverseTangentSlice data hclean x u))
      (inverseTangentSlice data hclean x u))
    (htangent : HasFDerivAt (inverseTangentSlice data hclean x)
      (fderiv ℝ (inverseTangentSlice data hclean x) u) u)
    (v : (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) :
    fderiv ℝ (inverseTangentSlice data hclean x) u v ∈
      (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.ker := by
  change fderiv ℝ data.forward (inverseTangentSlice data hclean x u)
      (fderiv ℝ (inverseTangentSlice data hclean x) u v) = 0
  have hcomp := fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_of_eventually_mem_stratum
    data hclean alpha x u hlocal hforward htangent
  have happly := congrArg (fun L => L v) hcomp
  simpa using happly

/-- An owned fixed-level ball carries a true F-side tangency certificate at
every point of that ball.  The normal coordinate is still frozen at `x`; the
statement only establishes the inclusion supplied by the literal fibre, and
therefore does not prematurely identify the variable normal bundle. -/
theorem exists_owned_fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_on_ball
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    (target_to_ambient :
      ((fderiv ℝ data.forward x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker) ≃L[ℝ]
          NSRSAmbient d) :
    ∃ r : ℝ, 0 < r ∧
      ∀ u ∈ Metric.ball
        (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r,
        (fderiv ℝ data.forward (inverseTangentSlice data hclean x u)).toLinearMap.comp
          (fderiv ℝ (inverseTangentSlice data hclean x) u).toLinearMap = 0 := by
  rcases exists_owned_c1_inverseTangentSlice_ball data hclean howner alpha hx target_to_ambient with
    ⟨r, hr, hball⟩
  refine ⟨r, hr, ?_⟩
  intro u hu
  apply fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_of_eventually_mem_stratum
    data hclean alpha x u
  · filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
    exact (hball v hv).1
  · exact ((hclean.1.differentiable (by norm_num)) _).hasFDerivAt
  · exact ((hball u hu).2.differentiableAt (by norm_num)).hasFDerivAt

end

end VPSP.P2NSRSFrozenSliceKernel

#print axioms VPSP.P2NSRSFrozenSliceKernel.fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_of_eventually_mem_stratum
#print axioms VPSP.P2NSRSFrozenSliceKernel.fderiv_inverseTangentSlice_apply_mem_forward_ker_of_eventually_mem_stratum
#print axioms VPSP.P2NSRSFrozenSliceKernel.exists_owned_fderiv_forward_comp_fderiv_inverseTangentSlice_eq_zero_on_ball
