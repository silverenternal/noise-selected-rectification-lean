import Research.NoiseSelectedRectification.P1IntrinsicEnergyAtlasCertificate
import Research.NoiseSelectedRectification.P1FiniteOutputNormalGram

/-!
# Derivative-linked intrinsic energy atlases

The generic intrinsic atlas budget intentionally accepts normal scales for
local Gaussian envelopes.  This specialization prevents them from being
called `J_perp` by comment alone: every scale is identified with the ordered
singular scale of the adjoint of a real nonlinear residual derivative at the
corresponding chart basepoint.  The Gram-product equality is then derived.
-/

namespace VPSP.P1DerivativeLinkedEnergyAtlasCertificate

open Filter Topology
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1FiniteOutputNormalGram
open VPSP.P1GeneralFiniteNormalUniformTightness
open VPSP.P1IntrinsicEnergyAtlasCertificate
open VPSP.P1IntrinsicEnergyAtlasCertificate.IntrinsicEnergyAtlasGeometryCertificate
open VPSP.P1RectangularNormalGram

noncomputable section

/-- The normal-coordinate count is the actual finite rank of the residual
space.  Keeping this expression visible makes the singular-scale index agree
definitionally with Mathlib's normal-Gram theorem. -/
abbrev residualDimension (m : ℕ) : ℕ :=
  Module.finrank ℝ (EuclideanSpace ℝ (Fin m))

/-- For Euclidean `R^m`, the residual-space rank is exactly `m`. -/
theorem residualDimension_eq (m : ℕ) : residualDimension m = m :=
  finrank_euclideanSpace_fin

/-- A finite-dimensional nonlinear specialization of an intrinsic atlas.

For every chart index, `chartBasepoint` is a real point in the domain of the
same residual map `f`.  The scale condition is coordinatewise equality to the
ordered singular scales of `(Df)^*`, not a detached equality of two scalar
products.  Its product-to-Gram consequence is proved below. -/
structure DerivativeLinkedEnergyAtlasCertificate {p d m : ℕ}
    (geometry : IntrinsicEnergyAtlasGeometryCertificate
      (G := EuclideanSpace ℝ (Fin m)) (Y := EuclideanSpace ℝ (Fin m))
      (p := p) (q := residualDimension m)) where
  f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)
  f_c1 : ContDiff ℝ 1 f
  chartBasepoint : ℕ → EuclideanSpace ℝ (Fin d)
  chartBasepoint_submersion : ∀ i,
    (fderiv ℝ f (chartBasepoint i)).toLinearMap.range = ⊤
  /-- The chart's normal Gaussian scales are the singular scales of the
  *actual* adjoint derivative at its real basepoint. -/
  normal_scale_eq_adjoint_singularScale : ∀ i k,
    geometry.data.normalScale i k =
      normalSingularScale (fderiv ℝ f (chartBasepoint i)).adjoint (k : ℕ)

namespace DerivativeLinkedEnergyAtlasCertificate

/-- The actual derivative restricted to its canonical normal space at a
chart basepoint.  This is derived directly from `fderiv`, rather than being a
normal restriction supplied by the atlas budget. -/
def normalRestriction {p d m : ℕ}
    {geometry : IntrinsicEnergyAtlasGeometryCertificate
      (G := EuclideanSpace ℝ (Fin m)) (Y := EuclideanSpace ℝ (Fin m))
      (p := p) (q := residualDimension m)}
    (certificate : DerivativeLinkedEnergyAtlasCertificate (d := d) geometry) (i : ℕ) :
    submersionNormalSpace certificate.f (certificate.chartBasepoint i) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
  submersionNormalRestriction certificate.f (certificate.chartBasepoint i)

/-- The actual normal restriction is onto at each chart basepoint, derived
from the recorded derivative-surjectivity condition. -/
theorem normalRestriction_range_eq_top {p d m : ℕ}
    {geometry : IntrinsicEnergyAtlasGeometryCertificate
      (G := EuclideanSpace ℝ (Fin m)) (Y := EuclideanSpace ℝ (Fin m))
      (p := p) (q := residualDimension m)}
    (certificate : DerivativeLinkedEnergyAtlasCertificate (d := d) geometry) (i : ℕ) :
    (certificate.normalRestriction i).toLinearMap.range = ⊤ := by
  exact submersionNormalRestriction_range_eq_top certificate.f (certificate.chartBasepoint i)
    (certificate.chartBasepoint_submersion i)

/-- Each declared chart basepoint lies in the strict-IFT local product chart
of the real residual map. -/
theorem chartBasepoint_mem_localProductChart_source {p d m : ℕ}
    {geometry : IntrinsicEnergyAtlasGeometryCertificate
      (G := EuclideanSpace ℝ (Fin m)) (Y := EuclideanSpace ℝ (Fin m))
      (p := p) (q := residualDimension m)}
    (certificate : DerivativeLinkedEnergyAtlasCertificate (d := d) geometry) (i : ℕ) :
    certificate.chartBasepoint i ∈
      (submersionLocalProductChart certificate.f certificate.f_c1 (certificate.chartBasepoint i)
        (certificate.chartBasepoint_submersion i)).source := by
  exact mem_submersionLocalProductChart_source certificate.f certificate.f_c1
    (certificate.chartBasepoint i) (certificate.chartBasepoint_submersion i)

/-- The product of the generic chart normal scales is exactly the residual
normal Gram Jacobian `sqrt(det(Df Df†))` at the corresponding real chart
basepoint.  This equality is derived from the pointwise singular-scale link
and Mathlib's normal-Gram product theorem. -/
theorem normalJacobianFactor_eq_submersionResidualGramJacobian {p d m : ℕ}
    {geometry : IntrinsicEnergyAtlasGeometryCertificate
      (G := EuclideanSpace ℝ (Fin m)) (Y := EuclideanSpace ℝ (Fin m))
      (p := p) (q := residualDimension m)}
    (certificate : DerivativeLinkedEnergyAtlasCertificate (d := d) geometry) (i : ℕ) :
    normalJacobianFactor geometry.data i =
      submersionResidualGramJacobian certificate.f (certificate.chartBasepoint i) := by
  unfold normalJacobianFactor submersionResidualGramJacobian residualNormalGramFactor
  symm
  exact normalGramFactor_eq_prod_coordinateScales_of_eq_normalSingularScale
    (fderiv ℝ certificate.f (certificate.chartBasepoint i)).adjoint
    (geometry.data.normalScale i)
    (certificate.normal_scale_eq_adjoint_singularScale i)

/-- Positivity of the exact chart-local `J_perp` follows from the real
submersion condition, independently of the generic local envelope. -/
theorem submersionResidualGramJacobian_pos_at_chartBasepoint {p d m : ℕ}
    {geometry : IntrinsicEnergyAtlasGeometryCertificate
      (G := EuclideanSpace ℝ (Fin m)) (Y := EuclideanSpace ℝ (Fin m))
      (p := p) (q := residualDimension m)}
    (certificate : DerivativeLinkedEnergyAtlasCertificate (d := d) geometry) (i : ℕ) :
    0 < submersionResidualGramJacobian certificate.f (certificate.chartBasepoint i) :=
  submersionResidualGramJacobian_pos certificate.f (certificate.chartBasepoint i)
    (certificate.chartBasepoint_submersion i)

/-- The generic allocated-atlas tail theorem is coupled to the derived
derivative identity at every chart basepoint.  Hence the tail budget is not
being interpreted through an unrelated normal-scale product. -/
theorem uniformRescaledAllocatedAtlasTail_and_GramIdentity {p d m : ℕ}
    {geometry : IntrinsicEnergyAtlasGeometryCertificate
      (G := EuclideanSpace ℝ (Fin m)) (Y := EuclideanSpace ℝ (Fin m))
      (p := p) (q := residualDimension m)}
    (certificate : DerivativeLinkedEnergyAtlasCertificate (d := d) geometry) :
    UniformRescaledAllocatedAtlasTail geometry.data ∧
      ∀ i, normalJacobianFactor geometry.data i =
        submersionResidualGramJacobian certificate.f (certificate.chartBasepoint i) :=
  ⟨geometry.uniformRescaledAllocatedAtlasTail,
    certificate.normalJacobianFactor_eq_submersionResidualGramJacobian⟩

end DerivativeLinkedEnergyAtlasCertificate

end

end VPSP.P1DerivativeLinkedEnergyAtlasCertificate

namespace VPSP.P1DerivativeLinkedEnergyAtlasCertificate.DerivativeLinkedEnergyAtlasCertificate

#print axioms normalRestriction_range_eq_top
#print axioms chartBasepoint_mem_localProductChart_source
#print axioms normalJacobianFactor_eq_submersionResidualGramJacobian
#print axioms submersionResidualGramJacobian_pos_at_chartBasepoint
#print axioms uniformRescaledAllocatedAtlasTail_and_GramIdentity

end VPSP.P1DerivativeLinkedEnergyAtlasCertificate.DerivativeLinkedEnergyAtlasCertificate
