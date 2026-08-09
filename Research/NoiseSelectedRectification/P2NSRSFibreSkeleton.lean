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

/-- The Gaussian factor used by the eventual intrinsic complexity.  It is
defined on the ambient point before any choice of cells or chart enumeration.
The factor is deliberately separate from `normalGram`: N1 must prove that the
relevant normal restriction is compatible with the literal stratum. -/
def gaussianWeight {d m : ℕ} {ι : Type*} [Countable ι]
    (_data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d) : ℝ :=
  Real.exp (-(‖x‖ ^ 2) / 2)

/-- The only admissible algebraic radius combination.  `reach`, `scale`, and
`remainder` are not stored in `NSRSFibreSkeleton`; N1 must derive them from
the literal residual and its normal geometry.  Keeping the combination here
prevents later proof nodes from silently changing the radius convention. -/
def usableRadiusFrom (reach scale remainder : ℝ) : ℝ :=
  min reach (scale / (2 * (remainder + 1)))

/-- Positivity of the fixed NSR-S radius convention.  The hypotheses are
exactly the three derived local facts needed by later modules; no user radius
or compactness parameter is hidden here. -/
theorem usableRadiusFrom_pos {reach scale remainder : ℝ}
    (hreach : 0 < reach) (hscale : 0 < scale) (hremainder : 0 ≤ remainder) :
    0 < usableRadiusFrom reach scale remainder := by
  unfold usableRadiusFrom
  apply lt_min hreach
  apply div_pos hscale
  positivity

/-- Pointwise form of the displayed NSR-S complexity integrand.  This is not
yet an integral and is not a summability premise.  The later Hausdorff
stratum integral must use normal fields derived from `forward`, while N2 must
derive the common physical allocation and all tails from that one integral. -/
def intrinsicGqIntegrand {d m : ℕ} {ι : Type*} [Countable ι]
    (q : ℕ) (data : NSRSFibreSkeleton d m ι) (x : NSRSAmbient d)
    (reach remainder : ℝ) : ℝ :=
  let scale := data.normalGram x
  let radius := usableRadiusFrom reach scale remainder
  data.gaussianWeight x / scale *
    (1 + radius⁻¹ ^ q + ((remainder + 1) / scale) ^ q +
      ((remainder + 1) / scale ^ 2) ^ q)

/-- A literal tube is always the image of a normal-coordinate map on a named
source set.  It is a definition rather than an NSR-S structure field: N1 has
to construct the source, chart, and injectivity; N2 has to prove the images
are a single strict physical allocation. -/
def tubeImage {d : ℕ} (source : Set (NSRSAmbient d))
    (chart : NSRSAmbient d → NSRSAmbient d) : Set (NSRSAmbient d) :=
  chart '' source

end NSRSFibreSkeleton

end

end VPSP.P2NSRSFibreSkeleton

#print axioms VPSP.P2NSRSFibreSkeleton.NSRSFibreSkeleton.zeroFibre_eq_iUnion
