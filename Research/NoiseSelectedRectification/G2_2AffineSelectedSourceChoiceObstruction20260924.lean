import Research.NoiseSelectedRectification.G2_2AffineCanonicalCertificateSourceTransport20260924
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Selected strict-IFT source choice obstruction and an explicit affine override

The strict inverse-function chart used by the canonical NSR-S cells takes its
open source from a `Classical.choose` witness.  This file gives a typed audit
of what the public API does and does not determine.  Two partial
homeomorphisms can have the same total to-function and contain the same base
point while having different sources.  Consequently affine formula equality
and proof irrelevance alone do not transport the literal selected source.

For comparison, the file also supplies a deliberately new explicit global
translation chart and a fixed-radius affine tube.  That tube has an
unconditional near-level nonescape theorem.  It is a redesign interface, not
an equality with the old `canonicalPhysicalRegion`.
-/

namespace VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924

open Set Metric
open VPSP.G2_2AffineSheetSkeleton20260923
open VPSP.G2_2AffineSheetTranslationAtom20260923
open VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923
open VPSP.P2NSRSPositiveWitnessOwnership
open VPSP.P1CleanStratumLocalGeometry

noncomputable section

/-! ## Typed source nonuniqueness -/

/-- The global identity partial homeomorphism. -/
def identityGlobal : OpenPartialHomeomorph ℝ ℝ :=
  (Homeomorph.refl ℝ).toOpenPartialHomeomorph

/-- An equally valid identity local equivalence, restricted to the open unit
ball. -/
def identityUnit : OpenPartialHomeomorph ℝ ℝ :=
  identityGlobal.restrOpen (Metric.ball 0 1) Metric.isOpen_ball

/-- Restricting a partial homeomorphism changes no value of its total
to-function. -/
theorem identityGlobal_coe_eq_identityUnit :
    (identityGlobal : ℝ → ℝ) = identityUnit := by
  funext x
  rfl

/-- Both legal choices contain the same selected base point. -/
theorem zero_mem_both_identity_sources :
    (0 : ℝ) ∈ identityGlobal.source ∩ identityUnit.source := by
  constructor
  · simp [identityGlobal]
  · simp [identityUnit, identityGlobal]

/-- Nevertheless their literal sources differ.  Hence the total chart
formula together with base membership does not determine a selected source. -/
theorem identity_sources_ne :
    identityGlobal.source ≠ identityUnit.source := by
  intro h
  have htwo : (2 : ℝ) ∈ identityGlobal.source := by simp [identityGlobal]
  rw [h] at htwo
  simp [identityUnit, identityGlobal] at htwo

/-- The exact generic source selected by Mathlib's strict inverse-function
construction is the `Classical.choose` open neighbourhood. -/
theorem strictIFT_source_eq_chosen
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E ≃L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f (f' : E →L[ℝ] F) a) :
    (hf.toOpenPartialHomeomorph f).source =
      Classical.choose hf.approximates_deriv_on_open_nhds := by
  rfl

/-- Proof irrelevance does identify two chart terms at one fixed base when
only the proof of `ContDiff` changes.  It does not compare the differently
indexed chart data at two translated base points. -/
theorem rankSelectedOrthogonalProductChart_proof_irrel
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E → F) (hf hg : ContDiff ℝ 1 f) (x : E) :
    rankSelectedOrthogonalProductChart f hf x =
      rankSelectedOrthogonalProductChart f hg x := by
  congr

/-! ## Explicit affine redesign middleware -/

abbrev AffinePlane :=
  VPSP.G2_2AffineSheetSkeleton20260923.Plane

/-- A global affine chart centred at a sheet point.  Unlike the strict-IFT
selector, its source is definitionally the whole ambient space. -/
def affineExplicitGlobalChart (q : affineSheetPlaneStratum ()) :
    OpenPartialHomeomorph AffinePlane AffinePlane :=
  (Homeomorph.subRight (q : AffinePlane)).toOpenPartialHomeomorph

@[simp]
theorem affineExplicitGlobalChart_apply
    (q : affineSheetPlaneStratum ()) (z : AffinePlane) :
    affineExplicitGlobalChart q z = z - (q : AffinePlane) := rfl

@[simp]
theorem affineExplicitGlobalChart_source
    (q : affineSheetPlaneStratum ()) :
    (affineExplicitGlobalChart q).source = (Set.univ : Set AffinePlane) := rfl

/-- The redesigned fixed-radius physical tube is the union of literal
ambient balls centred on the literal affine stratum. -/
def affineExplicitPhysicalTube (r : ℝ) : Set AffinePlane :=
  ⋃ q : affineSheetPlaneStratum (), Metric.ball (q : AffinePlane) r

theorem mem_affineExplicitPhysicalTube_of_dist_lt
    (r : ℝ) (q : affineSheetPlaneStratum ()) {z : AffinePlane}
    (hz : dist z (q : AffinePlane) < r) :
    z ∈ affineExplicitPhysicalTube r := by
  exact Set.mem_iUnion.2 ⟨q, hz⟩

/-- The explicit unit tube has unconditional affine near-level nonescape at
the concrete level `1 / sqrt 2`. -/
theorem affineSheet_explicitPhysicalTube_nonescape :
    ∀ z : AffinePlane,
      ‖affineSheetNSRSSkeleton.residual z‖ < 1 / Real.sqrt 2 →
        z ∈ affineExplicitPhysicalTube 1 := by
  intro z hz
  obtain ⟨q, hq⟩ :=
    affineSheet_residual_capture_by_horizontal_projection 1 (by norm_num) z hz
  exact mem_affineExplicitPhysicalTube_of_dist_lt 1 q hq

/-- The redesign can be packaged with the same quantifier shape as a
near-level nonescape predicate, but its region is the explicit tube above. -/
def HasAffineExplicitNearLevelNonescape : Prop :=
  ∃ level : ℝ, 0 < level ∧ ∀ z : AffinePlane,
    ‖affineSheetNSRSSkeleton.residual z‖ < level →
      z ∈ affineExplicitPhysicalTube 1

theorem hasAffineExplicitNearLevelNonescape :
    HasAffineExplicitNearLevelNonescape := by
  refine ⟨1 / Real.sqrt 2, by positivity, ?_⟩
  exact affineSheet_explicitPhysicalTube_nonescape

end
end VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924

#print axioms VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924.identity_sources_ne
#print axioms VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924.strictIFT_source_eq_chosen
#print axioms VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924.rankSelectedOrthogonalProductChart_proof_irrel
#print axioms VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924.affineSheet_explicitPhysicalTube_nonescape
#print axioms VPSP.G2_2AffineSelectedSourceChoiceObstruction20260924.hasAffineExplicitNearLevelNonescape
