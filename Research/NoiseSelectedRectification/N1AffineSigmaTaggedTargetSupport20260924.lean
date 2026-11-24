import Research.NoiseSelectedRectification.N1AffineCountablePiecewiseMapCOVAssembly20260924

/-!
# Sigma-tagged target supports for countable affine COV assembly

Disjoint source cells do not make the images of cell-dependent selected maps
disjoint: two different maps can send points from different cells to the same
target point.  This file records both the exact obstruction and the minimal
common-target repair.  Each component is embedded in the dependent sum
`Sigma Y`; its literal support is the fibre with first coordinate equal to
the component index.  Those fibres are disjoint independently of any overlap
between the untagged selected images.

The final theorem is a caller of the countable piecewise-map package.  It
also accepts positivity at one designated index and turns it into the
existential positive-component input required by normalization.  Thus the
positive witness belongs to the same literal source-measure family that is
summed by the caller.
-/

namespace VPSP.N1AffineSigmaTaggedTargetSupport20260924

open Set MeasureTheory
open scoped ENNReal
open VPSP.N1AffineCountableMeasureCOVAssembly20260924
open VPSP.N1AffineCountablePiecewiseMapCOVAssembly20260924
open VPSP.N1AffineVariableCorrectionNormalizedTransport20260924
open VPSP.N1AffineNormalizeMeasureProbabilityMiddleware20260924

noncomputable section

variable {I X : Type*} {Y : I → Type*}

/-- The literal component support in a dependent common target.  It does not
mention the image of the selected map, which may overlap another component's
untagged image. -/
def sigmaTargetFibre (Y : I → Type*) (i : I) : Set (Sigma Y) :=
  {z | z.1 = i}

theorem pairwiseDisjoint_sigmaTargetFibre (Y : I → Type*) :
    Pairwise (Function.onFun Disjoint (sigmaTargetFibre Y)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro z hzi hzj
  exact hij (hzi.symm.trans hzj)

/-- Global injectivity would make literal images of disjoint source supports
disjoint.  This is the precise sufficient condition for the untagged route. -/
theorem pairwiseDisjoint_image_of_injective
    (sourceSupport : I → Set X)
    (hsourceDisjoint : Pairwise (Function.onFun Disjoint sourceSupport))
    {Z : Type*} (f : X → Z) (hf : Function.Injective f) :
    Pairwise (Function.onFun Disjoint (fun i => f '' sourceSupport i)) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  rintro z ⟨x, hxi, rfl⟩ ⟨y, hyj, hxy⟩
  have : x = y := hf hxy.symm
  subst y
  exact Set.disjoint_left.1 (hsourceDisjoint hij) hxi hyj

/-- Exact obstruction to deriving target-image disjointness from source
disjointness alone: one cross-component collision already defeats it. -/
theorem not_disjoint_images_of_cross_collision
    {Z : Type*} (sourceSupport : I → Set X) (localMap : I → X → Z)
    {i j : I} {x y : X} (hxi : x ∈ sourceSupport i)
    (hyj : y ∈ sourceSupport j) (hcollision : localMap i x = localMap j y) :
    ¬ Disjoint (localMap i '' sourceSupport i)
      (localMap j '' sourceSupport j) := by
  intro hdisjoint
  exact Set.disjoint_left.1 hdisjoint
    ⟨x, hxi, rfl⟩ ⟨y, hyj, hcollision.symm⟩

section Measure

variable [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)]

/-- Embed the `i`th target measure in the `i`th summand of the common Sigma
target. -/
def sigmaTaggedTargetMeasure
    (nu : ∀ i, Measure (Y i)) (i : I) : Measure (Sigma Y) :=
  Measure.map (Sigma.mk i) (nu i)

/-- A Sigma-tagged target measure is supported on its literal index fibre.
Measurability is stated explicitly because it is the only property of the
chosen measurable structure on the dependent sum used here. -/
theorem sigmaTaggedTargetMeasure_compl_fibre
    (nu : ∀ i, Measure (Y i))
    (hinclusion : ∀ i, Measurable (Sigma.mk i : Y i → Sigma Y))
    (hfibre : ∀ i, MeasurableSet (sigmaTargetFibre Y i)) (i : I) :
    sigmaTaggedTargetMeasure nu i (sigmaTargetFibre Y i)ᶜ = 0 := by
  rw [sigmaTaggedTargetMeasure,
    Measure.map_apply (hinclusion i) (hfibre i).compl]
  simp [sigmaTargetFibre]

/-- A designated positive member produces the existential witness consumed
by the countable assembly, without changing the component family. -/
theorem exists_positive_component_of_designated
    (mu : I → Measure X) (iPositive : I)
    (hpositive : 0 < mu iPositive Set.univ) :
    ∃ i, 0 < mu i Set.univ :=
  ⟨iPositive, hpositive⟩

/-- Countable global caller with a dependent Sigma common target.  Tags close
literal target-support disjointness even when the selected-map images in the
individual codomains overlap after forgetting their indices. -/
theorem countable_piecewise_sigmaTagged_normalized_probability_COV_package
    [Countable I]
    (cell : I → Set X) (localMap : ∀ i, X → Y i)
    (fallback : X → Sigma Y)
    (mu : I → Measure X) (nu : ∀ i, Measure (Y i))
    (hcell : ∀ i, MeasurableSet (cell i))
    (hsourceDisjoint : Pairwise (Function.onFun Disjoint cell))
    (hlocal : ∀ i, Measurable (localMap i))
    (hinclusion : ∀ i, Measurable (Sigma.mk i : Y i → Sigma Y))
    (hfibre : ∀ i, MeasurableSet (sigmaTargetFibre Y i))
    (hfallback : Measurable fallback)
    (hCOV : ∀ i, Measure.map (localMap i) (mu i) = nu i)
    (hsourceSupport : ∀ i, mu i (cell i)ᶜ = 0)
    (iPositive : I) (hpositive : 0 < mu iPositive Set.univ)
    (hfinite : (∑' i, mu i Set.univ) ≠ ∞) :
    (Pairwise fun i j => Measure.MutuallySingular (mu i) (mu j)) ∧
    (Pairwise fun i j => Measure.MutuallySingular
      (sigmaTaggedTargetMeasure nu i) (sigmaTaggedTargetMeasure nu j)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure (Measure.sum mu)) ∧
    IsProbabilityMeasure (affineNormalizeMeasure
      (Measure.sum (sigmaTaggedTargetMeasure nu))) ∧
    Measure.map
        (countablePiecewiseMap cell
          (fun i x => Sigma.mk i (localMap i x)) fallback)
        (affineNormalizeMeasure (Measure.sum mu)) =
      affineNormalizeMeasure
        (Measure.sum (sigmaTaggedTargetMeasure nu)) := by
  have htaggedCOV : ∀ i,
      Measure.map (fun x => Sigma.mk i (localMap i x)) (mu i) =
        sigmaTaggedTargetMeasure nu i := by
    intro i
    change Measure.map ((Sigma.mk i) ∘ localMap i) (mu i) =
      Measure.map (Sigma.mk i) (nu i)
    rw [← Measure.map_map (hinclusion i) (hlocal i), hCOV i]
  exact countable_piecewise_normalized_probability_COV_package
    cell (fun i x => Sigma.mk i (localMap i x)) fallback mu
    (sigmaTaggedTargetMeasure nu) (sigmaTargetFibre Y)
    hcell hsourceDisjoint (fun i => (hinclusion i).comp (hlocal i))
    hfallback htaggedCOV hsourceSupport
    (sigmaTaggedTargetMeasure_compl_fibre nu hinclusion hfibre)
    (pairwiseDisjoint_sigmaTargetFibre Y)
    (exists_positive_component_of_designated mu iPositive hpositive) hfinite

end Measure

end
end VPSP.N1AffineSigmaTaggedTargetSupport20260924

#print axioms VPSP.N1AffineSigmaTaggedTargetSupport20260924.pairwiseDisjoint_sigmaTargetFibre
#print axioms VPSP.N1AffineSigmaTaggedTargetSupport20260924.pairwiseDisjoint_image_of_injective
#print axioms VPSP.N1AffineSigmaTaggedTargetSupport20260924.not_disjoint_images_of_cross_collision
#print axioms VPSP.N1AffineSigmaTaggedTargetSupport20260924.sigmaTaggedTargetMeasure_compl_fibre
#print axioms VPSP.N1AffineSigmaTaggedTargetSupport20260924.exists_positive_component_of_designated
#print axioms VPSP.N1AffineSigmaTaggedTargetSupport20260924.countable_piecewise_sigmaTagged_normalized_probability_COV_package
