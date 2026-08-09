import Research.NoiseSelectedRectification.P2NSRSCanonicalCellCover

/-!
# Intrinsic normal-volume calibration at canonical NSR-S cell bases

The countable canonical COV cover supplies actual nonlinear square charts.
This file records the complementary, frame-free **linear normal-volume** fact
at each of their bases: the derivative-derived NSR-S Gram is precisely the
Hausdorff-volume multiplier of the true normal derivative.  The conclusion is
deliberately pointwise-linear.  It supplies the `J_alpha` side of a future
nonlinear coarea proof, but does not claim that a square ambient determinant
already equals a Hausdorff density throughout a cell.
-/

namespace VPSP.P2NSRSNormalGramBase

open MeasureTheory Set
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- The Gram factor used by NSR-S is strictly positive at every literal
stratum point.  Positivity comes from the true derivative on its canonical
normal space, rather than from a chart-specific regularizer. -/
theorem normalGram_pos_on_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (alpha : ι) {x : NSRSAmbient d} (_hx : x ∈ data.stratum alpha) :
    0 < data.normalGram x := by
  rw [normalGram_eq_trueNormalGram data x]
  exact normalGramFactor_submersionNormalRestriction_pos data.forward x

/-- The reciprocal NSR-S normal Gram is a genuine positive inverse volume
coefficient.  This is the sign/orientation needed by a later inverse-residual
coarea map; it is not inferred from an arbitrary square ambientization. -/
theorem reciprocal_normalGram_pos_on_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    0 < (data.normalGram x)⁻¹ :=
  inv_pos.mpr (normalGram_pos_on_stratum data alpha hx)

/-- The true normal derivative at a literal NSR-S base point has exactly the
Hausdorff-volume multiplier stored by the F-side skeleton.  This is an actual
measure identity for every Borel normal set, not a symbolic determinant
annotation. -/
theorem euclideanHausdorffMeasure_image_trueNormal_eq_dataNormalGram
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (alpha : ι) {x : NSRSAmbient d} (_hx : x ∈ data.stratum alpha)
    [MeasurableSpace (submersionNormalSpace data.forward x)]
    [BorelSpace (submersionNormalSpace data.forward x)]
    [MeasurableSpace (NSRSAmbient m)] [BorelSpace (NSRSAmbient m)]
    (s : Set (submersionNormalSpace data.forward x)) :
    μHE[Module.finrank ℝ (submersionNormalSpace data.forward x)]
        (submersionNormalRestriction data.forward x '' s) =
      ENNReal.ofReal (data.normalGram x) * volume s := by
  rw [normalGram_eq_trueNormalGram data x]
  exact euclideanHausdorffMeasure_image_eq_normalGramFactor_mul_volume
    (submersionNormalRestriction data.forward x) s

end

end VPSP.P2NSRSNormalGramBase

#print axioms VPSP.P2NSRSNormalGramBase.normalGram_pos_on_stratum
#print axioms VPSP.P2NSRSNormalGramBase.euclideanHausdorffMeasure_image_trueNormal_eq_dataNormalGram
