import Research.NoiseSelectedRectification.P1CleanStratumLocalRecognition
import Research.NoiseSelectedRectification.P1RankSelectedInverseTubeDifferential
import Research.NoiseSelectedRectification.P1RankSelectedProductChartRegularity
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Euclidean rank-selected product coordinates

The topological implicit-function chart uses Lean's ordinary product type,
whose default norm is the max norm.  That is appropriate for local topology
but not for a Euclidean normal-volume or Gaussian calculation.  This module
introduces the explicit `WithLp 2` transport used at those measure-theoretic
boundaries.  It changes no fibre or chart ownership; it only makes the metric
choice explicit.
-/

namespace VPSP.P2NSRSEuclideanProductCoordinate

open Filter Topology MeasureTheory
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1CleanStratumLocalRecognition
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1OrthogonalSubmersionProductChart
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P1RankSelectedProductChartRegularity

noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The explicit `WithLp 2` transport used by NSR-S is volume preserving
between the raw product's product Lebesgue measure and its Euclidean product
realisation.  This is the missing measure-level counterpart to the existing
metric transport: it permits a later Fubini calculation in raw normal×tangent
coordinates without silently replacing the max-norm product by an L2 space. -/
theorem measurePreserving_withLpProd_toLp
    (A K : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [MeasurableSpace K] [BorelSpace K]
    [FiniteDimensional ℝ K] :
    MeasurePreserving (WithLp.toLp 2 : A × K → WithLp 2 (A × K)) volume volume := by
  exact WithLp.volume_preserving_toLp A K

/-- The reverse Euclidean-to-product transport is also volume preserving.
Together with `measurePreserving_withLpProd_toLp`, this exposes an actual
Fubini-compatible coordinate change rather than an untracked norm coercion. -/
theorem measurePreserving_withLpProd_ofLp
    (A K : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [MeasurableSpace K] [BorelSpace K]
    [FiniteDimensional ℝ K] :
    MeasurePreserving (@WithLp.ofLp 2 (A × K) : WithLp 2 (A × K) → A × K) volume volume := by
  exact WithLp.volume_preserving_ofLp A K

/-- The volume-preserving Euclidean product transport gives the exact Fubini
identity used by the ambient-COV route.  Integrability is a visible premise:
the theorem does not manufacture the common NSR-S envelope that later proves
it for nonlinear likelihoods. -/
theorem integral_withLpProd_eq_iterated
    (A K : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [MeasurableSpace K] [BorelSpace K]
    [FiniteDimensional ℝ K]
    (g : WithLp 2 (A × K) → ℝ)
    (hg : Integrable (fun p : A × K => g (WithLp.toLp 2 p))) :
    (∫ q, g q ∂volume) =
      ∫ a : A, ∫ k : K, g (WithLp.toLp 2 (a, k)) := by
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : A × K → WithLp 2 (A × K)) := by
    change MeasurableEmbedding ((WithLp.homeomorphProd 2 A K).symm)
    exact (WithLp.homeomorphProd 2 A K).symm.measurableEmbedding
  calc
    (∫ q, g q ∂volume) = ∫ p : A × K, g (WithLp.toLp 2 p) ∂volume :=
      (measurePreserving_withLpProd_toLp A K).integral_comp hemb g |>.symm
    _ = ∫ a : A, ∫ k : K, g (WithLp.toLp 2 (a, k)) := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      exact MeasureTheory.integral_prod
        (fun p : A × K => g (WithLp.toLp 2 p)) hg

/-- The same Fubini transport for a Borel Euclidean cell.  This is the form
consumed by an actual local COV image: the domain need not be a rectangle,
and the indicator stays inside the iterated integral.  Consequently no later
NSR-S argument may replace an owned curved cell by an unproved product set. -/
theorem integralOn_withLpProd_eq_iterated_indicator
    (A K : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [MeasurableSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [MeasurableSpace K] [BorelSpace K]
    [FiniteDimensional ℝ K]
    (C : Set (WithLp 2 (A × K))) (hC : MeasurableSet C)
    (g : WithLp 2 (A × K) → ℝ)
    (hg : Integrable (((WithLp.toLp 2) ⁻¹' C).indicator
      (fun p : A × K => g (WithLp.toLp 2 p)))) :
    (∫ q in C, g q ∂volume) =
      ∫ a : A, ∫ k : K,
        ((WithLp.toLp 2) ⁻¹' C).indicator
          (fun p : A × K => g (WithLp.toLp 2 p)) (a, k) := by
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : A × K → WithLp 2 (A × K)) := by
    change MeasurableEmbedding ((WithLp.homeomorphProd 2 A K).symm)
    exact (WithLp.homeomorphProd 2 A K).symm.measurableEmbedding
  have hindicator : (fun p : A × K => C.indicator g (WithLp.toLp 2 p)) =
      ((WithLp.toLp 2) ⁻¹' C).indicator
        (fun p : A × K => g (WithLp.toLp 2 p)) := by
    funext p
    by_cases hp : WithLp.toLp 2 p ∈ C <;> simp [Set.indicator, hp]
  have hg' : Integrable (fun p : A × K =>
      C.indicator g (WithLp.toLp 2 p)) := by
    rw [hindicator]
    exact hg
  calc
    (∫ q in C, g q ∂volume) = ∫ q, C.indicator g q ∂volume :=
      (integral_indicator hC).symm
    _ = ∫ p : A × K, C.indicator g (WithLp.toLp 2 p) ∂volume :=
      ((measurePreserving_withLpProd_toLp A K).integral_comp hemb (C.indicator g)).symm
    _ = ∫ a : A, ∫ k : K,
        ((WithLp.toLp 2) ⁻¹' C).indicator
          (fun p : A × K => g (WithLp.toLp 2 p)) (a, k) := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      rw [hindicator]
      exact MeasureTheory.integral_prod
        ((WithLp.toLp 2 ⁻¹' C).indicator (fun p : A × K => g (WithLp.toLp 2 p))) hg

/-- The rank-selected derivative, transported from the IFT's max-norm product
target to its explicit Euclidean `L²` product realisation. -/
noncomputable def euclideanRankSelectedProductDerivative
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    E →L[ℝ] WithLp 2
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    ((fderiv ℝ f x).toLinearMap.range)
    ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm.toContinuousLinearMap.comp
      (rankSelectedOrthogonalProductDerivative f hf x)

/-- The transported Euclidean derivative is itself a genuine continuous linear
equivalence.  This is a topology-and-finite-dimension fact only; its metric
Jacobian is calibrated separately through the explicit normal/tangent block
form rather than through the raw max-norm product equivalence. -/
noncomputable def euclideanRankSelectedProductDerivativeEquiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    E ≃L[ℝ] WithLp 2
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  (rankSelectedOrthogonalProductDerivativeEquiv f hf x).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm

omit [FiniteDimensional ℝ F] in
/-- The continuous-linear component of the preceding equivalence is exactly
the Euclidean rank-selected derivative; no unverified coordinate replacement
occurs in the transport. -/
theorem coe_euclideanRankSelectedProductDerivativeEquiv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (euclideanRankSelectedProductDerivativeEquiv f hf x).toContinuousLinearMap =
      euclideanRankSelectedProductDerivative f hf x := by
  rfl

/-- The actual rank-selected residual/tangent coordinate, transported to the
Euclidean product used by normal Gaussian integration.  The underlying fibre
recognition is unchanged from the IFT coordinate; `WithLp.toLp` only changes
the normed target structure. -/
noncomputable def euclideanRankSelectedProductCoordinate
    (f : E → F) (_hf : ContDiff ℝ 1 f) (x z : E) :
    WithLp 2
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
  WithLp.toLp 2
    (derivativeRangeResidual f x z,
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x))

/-- The same local IFT chart, post-composed with the canonical homeomorphism
from the raw product into the Euclidean `WithLp 2` product.  It is an actual
open partial homeomorphism, so subsequent physical tube cells retain the
original source and target ownership rather than acquiring a second atlas. -/
noncomputable def euclideanRankSelectedProductChart
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    OpenPartialHomeomorph E (WithLp 2
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)) :=
  (rankSelectedOrthogonalProductChart f hf x).transHomeomorph
    (WithLp.homeomorphProd 2
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm

omit [FiniteDimensional ℝ F] in
/-- Euclideanisation does not create a new source-side atlas: its local chart
source is definitionally the source of the original rank-selected IFT chart. -/
theorem euclideanRankSelectedProductChart_source
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    (euclideanRankSelectedProductChart f hf x).source =
      (rankSelectedOrthogonalProductChart f hf x).source := rfl

omit [FiniteDimensional ℝ F] in
/-- Target membership is transported by the literal `WithLp.ofLp` map back to
the original IFT target.  Thus all existing target-validity and ownership
facts can be reused with an explicit metric transport. -/
theorem mem_euclideanRankSelectedProductChart_target_iff
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (q : WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)) :
    q ∈ (euclideanRankSelectedProductChart f hf x).target ↔
      WithLp.ofLp q ∈ (rankSelectedOrthogonalProductChart f hf x).target := Iff.rfl

omit [FiniteDimensional ℝ F] in
/-- The physical inverse is unchanged after converting Euclidean coordinates
back to the IFT's raw product representation. -/
theorem euclideanRankSelectedProductChart_symm_apply
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (q : WithLp 2 ((fderiv ℝ f x).toLinearMap.range ×
      (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)) :
    (euclideanRankSelectedProductChart f hf x).symm q =
      (rankSelectedOrthogonalProductChart f hf x).symm (WithLp.ofLp q) := rfl

omit [FiniteDimensional ℝ F] in
/-- The Euclidean chart is pointwise the explicit transported coordinate. -/
theorem euclideanRankSelectedProductChart_apply
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) :
    euclideanRankSelectedProductChart f hf x z =
      euclideanRankSelectedProductCoordinate f hf x z := by
  rfl

omit [FiniteDimensional ℝ F] in
/-- The Euclideanised coordinate has the transported actual strict derivative
at its selected base point; no new differentiability field is supplied. -/
theorem hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    HasStrictFDerivAt (euclideanRankSelectedProductCoordinate f hf x)
      (euclideanRankSelectedProductDerivative f hf x) x := by
  let transport :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) →L[ℝ]
      WithLp 2
        ((fderiv ℝ f x).toLinearMap.range ×
          (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm.toContinuousLinearMap
  change HasStrictFDerivAt
    (transport ∘ fun z => (derivativeRangeResidual f x z,
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)))
    (transport.comp (rankSelectedOrthogonalProductDerivative f hf x)) x
  exact transport.hasStrictFDerivAt.comp x
    (hasStrictFDerivAt_rankSelectedOrthogonalProductCoordinate f hf x)

omit [FiniteDimensional ℝ F] in
/-- The transported Euclidean rank-selected coordinate is genuinely `C¹` on
the ambient space.  This is the derivative source needed to differentiate the
local identity `Psi ∘ Xi = id` away from the selected base point; it is not
inferred from a base strict derivative. -/
theorem contDiff_euclideanRankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    ContDiff ℝ 1 (euclideanRankSelectedProductCoordinate f hf x) := by
  let transport :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) →L[ℝ]
      WithLp 2
        ((fderiv ℝ f x).toLinearMap.range ×
          (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm.toContinuousLinearMap
  change ContDiff ℝ 1
    (transport ∘ fun z => (derivativeRangeResidual f x z,
      orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (z - x)))
  exact transport.contDiff.comp
    (contDiff_rankSelectedProductCoordinate f hf x)

omit [FiniteDimensional ℝ F] in
/-- Exact non-base derivative of the Euclidean residual/tangent coordinate.
The first component is the *live* derivative of the frozen projected
residual, while the second component is the fixed orthogonal kernel
coordinate.  This is the block input for the fixed-normal calculation; it
does not freeze the live residual derivative at the chart centre. -/
theorem fderiv_euclideanRankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) :
    fderiv ℝ (euclideanRankSelectedProductCoordinate f hf x) z =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ
        ((fderiv ℝ f x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm.toContinuousLinearMap).comp
        ((fderiv ℝ (derivativeRangeResidual f x) z).prod
          (orthogonalKernelCoordinate
            (fderiv ℝ (derivativeRangeResidual f x) x))) := by
  let transport :
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) →L[ℝ]
      WithLp 2
        ((fderiv ℝ f x).toLinearMap.range ×
          (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm.toContinuousLinearMap
  change fderiv ℝ
      (transport ∘ fun w => (derivativeRangeResidual f x w,
        orthogonalKernelCoordinate (fderiv ℝ (derivativeRangeResidual f x) x) (w - x))) z = _
  exact (transport.hasFDerivAt.comp z
    (hasFDerivAt_rankSelectedProductCoordinate_at f hf x z)).fderiv

/-- The genuine first projection of an `L²` product coordinate.  Naming this
map prevents a later proof from applying the ordinary max-norm-product
projection directly to a `WithLp 2` coordinate. -/
noncomputable def euclideanProductFst
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    WithLp 2 (A × K) →L[ℝ] A :=
  (ContinuousLinearMap.fst ℝ A K).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ A K).toContinuousLinearMap

/-- The genuine second projection of an `L²` product coordinate. -/
noncomputable def euclideanProductSnd
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    WithLp 2 (A × K) →L[ℝ] K :=
  (ContinuousLinearMap.snd ℝ A K).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ A K).toContinuousLinearMap

/-- Normal-coordinate inclusion into an `L²` product. -/
noncomputable def euclideanProductInl
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    A →L[ℝ] WithLp 2 (A × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ A K).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ A K)

/-- Tangent-coordinate inclusion into an `L²` product. -/
noncomputable def euclideanProductInr
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    K →L[ℝ] WithLp 2 (A × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ A K).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ A K)

/-- The Euclidean first projection sends a pure normal coordinate to itself. -/
theorem euclideanProductFst_comp_inl
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    (euclideanProductFst A K).comp (euclideanProductInl A K) =
      ContinuousLinearMap.id ℝ A := by
  apply ContinuousLinearMap.ext
  intro a
  simp [euclideanProductFst, euclideanProductInl, ContinuousLinearMap.comp_apply]

/-- The Euclidean first projection annihilates a pure tangent coordinate. -/
theorem euclideanProductFst_comp_inr
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    (euclideanProductFst A K).comp (euclideanProductInr A K) = 0 := by
  apply ContinuousLinearMap.ext
  intro k
  simp [euclideanProductFst, euclideanProductInr, ContinuousLinearMap.comp_apply]

/-- The Euclidean second projection annihilates a pure normal coordinate. -/
theorem euclideanProductSnd_comp_inl
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    (euclideanProductSnd A K).comp (euclideanProductInl A K) = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  simp [euclideanProductSnd, euclideanProductInl, ContinuousLinearMap.comp_apply]

/-- The Euclidean second projection sends a pure tangent coordinate to itself. -/
theorem euclideanProductSnd_comp_inr
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    (euclideanProductSnd A K).comp (euclideanProductInr A K) =
      ContinuousLinearMap.id ℝ K := by
  apply ContinuousLinearMap.ext
  intro k
  simp [euclideanProductSnd, euclideanProductInr, ContinuousLinearMap.comp_apply]

/-- Exact normal--tangent reconstruction in the Euclidean product.  This is
the typed `WithLp 2` replacement for silently decomposing a raw product
vector into its two coordinates. -/
theorem euclideanProduct_inl_fst_add_inr_snd
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (q : WithLp 2 (A × K)) :
    euclideanProductInl A K (euclideanProductFst A K q) +
      euclideanProductInr A K
        ((WithLp.prodContinuousLinearEquiv 2 ℝ A K) q).2 = q := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ A K
  rw [show q = e.symm (e q) from (e.symm_apply_apply q).symm]
  simp [e, euclideanProductFst, euclideanProductInl, euclideanProductInr,
    ContinuousLinearMap.comp_apply, ← WithLp.toLp_add]
  exact WithLp.toLp_ofLp 2 q

/-- A Euclidean product vector with vanishing first block is exactly a pure
tangent inclusion.  This lemma is used to recover the full live residual
kernel from the tangent derivative of the local inverse. -/
theorem euclideanProduct_eq_inr_of_fst_eq_zero
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (q : WithLp 2 (A × K))
    (hfst : euclideanProductFst A K q = 0) :
    q = euclideanProductInr A K
      ((WithLp.prodContinuousLinearEquiv 2 ℝ A K) q).2 := by
  calc
    q = euclideanProductInl A K (euclideanProductFst A K q) +
        euclideanProductInr A K ((WithLp.prodContinuousLinearEquiv 2 ℝ A K) q).2 :=
      (euclideanProduct_inl_fst_add_inr_snd A K q).symm
    _ = euclideanProductInr A K ((WithLp.prodContinuousLinearEquiv 2 ℝ A K) q).2 := by
      rw [hfst]
      exact zero_add _

/-- Pure tangent inclusion in the Euclidean product is injective.  Keeping
this as a typed lemma prevents a later kernel argument from silently reverting
to the raw product representation. -/
theorem euclideanProductInr_injective
    (A K : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K] :
    Function.Injective (euclideanProductInr A K) := by
  intro k l hkl
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ A K
  have hpair := congrArg e hkl
  have hsnd : (0, k).2 = (0, l).2 := by
    simpa [e, euclideanProductInr, ContinuousLinearMap.comp_apply] using
      congrArg Prod.snd hpair
  exact hsnd

/-- Every continuous linear map out of the Euclidean product is exactly the
sum of its normal and tangent blocks.  This is the typed block expansion used
to expose the shear component of the live inverse differential. -/
theorem continuousLinearMap_eq_euclideanProduct_blocks
    (A K E : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : WithLp 2 (A × K) →L[ℝ] E) :
    D = ((D.comp (euclideanProductInl A K)).comp (euclideanProductFst A K)) +
      ((D.comp (euclideanProductInr A K)).comp (euclideanProductSnd A K)) := by
  apply ContinuousLinearMap.ext
  intro q
  let k := (WithLp.prodContinuousLinearEquiv 2 ℝ A K q).2
  change D q = D ((euclideanProductInl A K) ((euclideanProductFst A K) q)) +
    D ((euclideanProductInr A K) k)
  exact (congrArg D (euclideanProduct_inl_fst_add_inr_snd A K q).symm).trans
    (map_add D _ _)

/-- Exact projected-normal/tangent/remainder decomposition of any Euclidean
product map.  The third term is the part of the normal block missed by an
arbitrary ambient linear projection `P`; when that part is later shown to be
tangent-valued it becomes the unit-volume shear parameter in C3. -/
theorem continuousLinearMap_eq_projectedNormal_tangent_remainder
    (A K E : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : WithLp 2 (A × K) →L[ℝ] E) (P : E →L[ℝ] E) :
    D = ((P.comp (D.comp (euclideanProductInl A K))).comp (euclideanProductFst A K)) +
      ((D.comp (euclideanProductInr A K)).comp (euclideanProductSnd A K)) +
      (((D.comp (euclideanProductInl A K) - P.comp (D.comp (euclideanProductInl A K))).comp
        (euclideanProductFst A K))) := by
  apply ContinuousLinearMap.ext
  intro q
  have hblocks := congrArg (fun M : WithLp 2 (A × K) →L[ℝ] E => M q)
    (continuousLinearMap_eq_euclideanProduct_blocks A K E D)
  simpa [ContinuousLinearMap.comp_apply] using hblocks.trans
    (by abel :
      D ((euclideanProductInl A K) ((euclideanProductFst A K) q)) +
        D ((euclideanProductInr A K) ((euclideanProductSnd A K) q)) =
        P (D ((euclideanProductInl A K) ((euclideanProductFst A K) q))) +
          D ((euclideanProductInr A K) ((euclideanProductSnd A K) q)) +
          (D ((euclideanProductInl A K) ((euclideanProductFst A K) q)) -
            P (D ((euclideanProductInl A K) ((euclideanProductFst A K) q)))) )

omit [FiniteDimensional ℝ F] in
/-- The first block of the Euclidean coordinate derivative is exactly the
live derivative of `derivativeRangeResidual`.  This is the formal C6 input:
the normal equation uses `D R_x(z)`, not a base-point surrogate. -/
theorem euclideanProductFst_comp_fderiv_euclideanRankSelectedProductCoordinate
    (f : E → F) (hf : ContDiff ℝ 1 f) (x z : E) :
    (euclideanProductFst ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).comp
      (fderiv ℝ (euclideanRankSelectedProductCoordinate f hf x) z) =
        fderiv ℝ (derivativeRangeResidual f x) z := by
  rw [fderiv_euclideanRankSelectedProductCoordinate]
  apply ContinuousLinearMap.ext
  intro w
  simp [euclideanProductFst, ContinuousLinearMap.comp_apply]

/-- The differentiable local inverse of the actual Euclidean rank-selected
coordinate.  This is constructed directly from the strict inverse theorem in
the same `WithLp 2` normed structure as the Gaussian/determinant calculation.
It is intentionally separate from the topological `OpenPartialHomeomorph`:
the latter transports literal ownership, while this map is the metric-coherent
inverse germ used for Euclidean Jacobians. -/
noncomputable def euclideanRankSelectedProductCoordinateLocalInverse
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    WithLp 2
      ((fderiv ℝ f x).toLinearMap.range ×
        (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) → E :=
  (hasStrictFDerivAt_euclideanRankSelectedProductCoordinate f hf x).localInverse
    (euclideanRankSelectedProductCoordinate f hf x)
    (euclideanRankSelectedProductDerivativeEquiv f hf x) x

omit [FiniteDimensional ℝ F] in
/-- The metric-coherent Euclidean local inverse has exactly the inverse of
the Euclidean rank-selected derivative at the selected coordinate.  This
closes the norm/topology coherence at the *germ* level; proving that this germ
has the same owned physical image as the topological inverse chart is a later
N1 COV-domain bridge, not something inferred by typeclass simplification. -/
theorem hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    HasStrictFDerivAt
      (euclideanRankSelectedProductCoordinateLocalInverse f hf x)
      ((euclideanRankSelectedProductDerivativeEquiv f hf x).symm).toContinuousLinearMap
      (euclideanRankSelectedProductCoordinate f hf x x) := by
  exact (hasStrictFDerivAt_euclideanRankSelectedProductCoordinate f hf x).to_localInverse

omit [FiniteDimensional ℝ F] in
/-- The metric-coherent Euclidean local inverse and the existing topological
inverse chart agree as germs at the selected coordinate.  This is the exact
bridge between Euclidean Jacobian calculations and the literal chart whose
source/target ownership is used elsewhere.  It is a germ equality only: a
common compact owned COV domain still has to be selected separately. -/
theorem eventuallyEq_euclideanLocalInverse_euclideanChart_symm
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E) :
    euclideanRankSelectedProductCoordinateLocalInverse f hf x =ᶠ[
      𝓝 (euclideanRankSelectedProductCoordinate f hf x x)]
      (euclideanRankSelectedProductChart f hf x).symm := by
  let rawChart := rankSelectedOrthogonalProductChart f hf x
  let euclideanChart := euclideanRankSelectedProductChart f hf x
  have hx : x ∈ rawChart.source :=
    mem_rankSelectedOrthogonalProductChart_source f hf x
  have hleft : ∀ᶠ z in 𝓝 x,
      euclideanChart.symm (euclideanRankSelectedProductCoordinate f hf x z) = z := by
    filter_upwards [rawChart.eventually_left_inverse hx] with z hz
    change rawChart.symm (rankSelectedProductCoordinate f hf x z) = z
    rw [rankSelectedProductCoordinate_eq_chart f hf x]
    exact hz
  let e := euclideanRankSelectedProductDerivativeEquiv f hf x
  have hstrict : HasStrictFDerivAt (euclideanRankSelectedProductCoordinate f hf x)
      e.toContinuousLinearMap x := by
    simpa [e, coe_euclideanRankSelectedProductDerivativeEquiv] using
      hasStrictFDerivAt_euclideanRankSelectedProductCoordinate f hf x
  have hunique := hstrict.localInverse_unique hleft
  filter_upwards [hunique] with y hy
  simpa [euclideanRankSelectedProductCoordinateLocalInverse, e] using hy.symm

omit [FiniteDimensional ℝ F] in
/-- In the explicit Euclidean target, the actual derivative separates normal
and tangent directions with the Pythagorean metric identity.  This is false
for the raw max-norm product and is therefore stated only after the transport.
-/
theorem sq_norm_euclideanRankSelectedProductDerivative_normal_add_tangent
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x)
    (k : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    ‖euclideanRankSelectedProductDerivative f hf x ((n : E) + (k : E))‖ ^ 2 =
      ‖rankSelectedNormalRestriction f x n‖ ^ 2 + ‖k‖ ^ 2 := by
  simp only [euclideanRankSelectedProductDerivative, ContinuousLinearMap.comp_apply, map_add]
  rw [rankSelectedOrthogonalProductDerivative_apply_originalNormal]
  change ‖(WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm
      (((rankSelectedNormalRestriction f x) n, 0) +
        orthogonalSubmersionChartDerivative
          (fderiv ℝ (derivativeRangeResidual f x) x) (k : E))‖ ^ 2 = _
  rw [orthogonalSubmersionChartDerivative_apply_tangent]
  simp only [Prod.mk_add_mk, add_zero, zero_add,
    WithLp.prodContinuousLinearEquiv_symm_apply]
  exact WithLp.prod_norm_sq_eq_of_L2 _

omit [FiniteDimensional ℝ F] in
/-- The Euclidean derivative has the literal normal--tangent block form.  This
is stronger than the norm identity: after the genuine orthogonal splitting of
the source, the normal block is the true range-selected derivative and the
tangent block is the identity.  It is the linear J1 input for a subsequent
intrinsic `normDet` calculation. -/
theorem euclideanRankSelectedProductDerivative_normal_add_tangent_apply
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : E)
    (n : submersionNormalSpace f x)
    (k : (fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker) :
    euclideanRankSelectedProductDerivative f hf x ((n : E) + (k : E)) =
      WithLp.toLp 2 (rankSelectedNormalRestriction f x n, k) := by
  simp only [euclideanRankSelectedProductDerivative, ContinuousLinearMap.comp_apply, map_add]
  rw [rankSelectedOrthogonalProductDerivative_apply_originalNormal]
  change (WithLp.prodContinuousLinearEquiv 2 ℝ
      ((fderiv ℝ f x).toLinearMap.range)
      ((fderiv ℝ (derivativeRangeResidual f x) x).toLinearMap.ker)).symm
      (((rankSelectedNormalRestriction f x) n, 0) +
        orthogonalSubmersionChartDerivative
          (fderiv ℝ (derivativeRangeResidual f x) x) (k : E)) = _
  rw [orthogonalSubmersionChartDerivative_apply_tangent]
  simp

end
end VPSP.P2NSRSEuclideanProductCoordinate

#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductDerivative
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.measurePreserving_withLpProd_toLp
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.measurePreserving_withLpProd_ofLp
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.integral_withLpProd_eq_iterated
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.integralOn_withLpProd_eq_iterated_indicator
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductDerivativeEquiv
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.coe_euclideanRankSelectedProductDerivativeEquiv
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductCoordinate
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.continuousLinearMap_eq_euclideanProduct_blocks
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.continuousLinearMap_eq_projectedNormal_tangent_remainder
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductChart
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductChart_source
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.mem_euclideanRankSelectedProductChart_target_iff
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductChart_symm_apply
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductChart_apply
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.hasStrictFDerivAt_euclideanRankSelectedProductCoordinate
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.contDiff_euclideanRankSelectedProductCoordinate
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductCoordinateLocalInverse
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.hasStrictFDerivAt_euclideanRankSelectedProductCoordinateLocalInverse
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.eventuallyEq_euclideanLocalInverse_euclideanChart_symm
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.sq_norm_euclideanRankSelectedProductDerivative_normal_add_tangent
#print axioms VPSP.P2NSRSEuclideanProductCoordinate.euclideanRankSelectedProductDerivative_normal_add_tangent_apply
