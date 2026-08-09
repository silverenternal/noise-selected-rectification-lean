import Research.NoiseSelectedRectification.P1CleanStratumLocalGeometry

/-!
# NSR-S F-side fibre skeleton

This is the first formal N0 object.  It records only a literal finite-
dimensional residual, its target, and a measurable disjoint decomposition of
the exact fibre.  The normal rank and Gram factor below are definitions from
the Fréchet derivative; neither is stored as a certificate.

In particular, this file deliberately has no atlas, chart enumeration,
summability assumption, allocation trace, posterior measure, or limiting
measure.  The proof obligations that derive normal windows and physical tube
images from this skeleton are the N1/N2 work, not hidden structure fields.
-/

namespace VPSP.P2NSRSFibreSkeleton

open Set
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RectangularNormalGram

noncomputable section

/-- The Euclidean ambient and residual codomains used by the finite-dimensional
NSR-S statement. -/
abbrev NSRSAmbient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Literal fibre data, before any normal-coordinate or posterior construction.
`stratum` is geometric fibre data, not a chart cover. -/
structure NSRSFibreSkeleton (d m : ℕ) (ι : Type*) [Countable ι] where
  forward : NSRSAmbient d → NSRSAmbient m
  target : NSRSAmbient m
  stratum : ι → Set (NSRSAmbient d)
  stratum_measurable : ∀ alpha, MeasurableSet (stratum alpha)
  strata_pairwise_disjoint : ∀ ⦃alpha beta : ι⦄, alpha ≠ beta →
    Disjoint (stratum alpha) (stratum beta)
  fibre_eq_iUnion : {x | forward x = target} = ⋃ alpha, stratum alpha

namespace NSRSFibreSkeleton

/-- The exact residual, defined from the literal forward map and target. -/
def residual {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : NSRSAmbient d → NSRSAmbient m :=
  fun x => data.forward x - data.target

/-- The exact zero fibre, defined rather than supplied independently. -/
def zeroFibre {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) : Set (NSRSAmbient d) :=
  {x | data.residual x = 0}

theorem zeroFibre_eq_iUnion {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) :
    data.zeroFibre = ⋃ alpha, data.stratum alpha := by
  change {x | data.forward x - data.target = 0} = ⋃ alpha, data.stratum alpha
  simpa [sub_eq_zero] using data.fibre_eq_iUnion

/-- The normal rank candidate is the rank of the actual Fréchet derivative.
Compatibility with the codimension of each literal stratum is a theorem to
be proved in N1, not a field of this skeleton. -/
def normalRank {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) : ℕ :=
  Module.finrank ℝ (fderiv ℝ data.forward x).toLinearMap.range

/-- The frame-invariant normal Gram factor is derived from the actual
rank-selected derivative. -/
def normalGram {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) : ℝ :=
  normalGramFactor (rankSelectedNormalRestriction data.forward x)

end NSRSFibreSkeleton

end

end VPSP.P2NSRSFibreSkeleton

#print axioms VPSP.P2NSRSFibreSkeleton.NSRSFibreSkeleton.zeroFibre_eq_iUnion
