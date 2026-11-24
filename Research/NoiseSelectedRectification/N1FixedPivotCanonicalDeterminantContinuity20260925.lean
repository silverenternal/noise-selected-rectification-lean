import Research.NoiseSelectedRectification.P2NSRSFixedPivotRangeProjection20260925

/-!
# Fixed-pivot canonical determinant continuity

The canonical local-COV chart uses a dependent range/kernel product at its
centre.  On one `normalPivotCell`, this file removes that dependent type from
the continuity question.  The resulting ordinary fixed finite matrix is the
Cramer transition from the derivative-image frame at the centre to the
derivative at the evaluation point.

All entries, and hence its determinant, are jointly continuous.  The final
algebraic task is isolated as the literal pointwise identity between this
fixed matrix determinant and the already registered canonical local-COV
determinant.  No new determinant, chart, index, or radius is substituted in
the reduction theorem.
-/

namespace VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925

open Set Topology
open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSPivotNormalScale
open VPSP.P2NSRSFixedPivotRangeProjection20260925
open VPSP.P2NSRSMovingCentreDeterminantLayers20260925

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The fixed finite normal transition matrix at centre `x` and evaluation
point `z`.  Its columns use the literal pivot normal frame at `x`; its rows
are the Cramer coefficients in the literal derivative-image frame at `x`.
-/
def fixedPivotNormalTransitionMatrix
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) (z : NSRSAmbient d) :
    Matrix {i : Fin m // i ∈ I} {i : Fin m // i ∈ I} ℝ :=
  fun i j => ∑ k : {l : Fin m // l ∈ I},
    pivotDerivativeGramInverseEntry f I i k x *
      inner ℝ (pivotDerivativeCoordinate f I k x)
        ((fderiv ℝ f z) (pivotNormalFrame f I x j))

/-- Every entry of the fixed-pivot normal transition matrix is jointly
continuous.  This is the analytic content of the moving-centre determinant
problem after the pivot index has been frozen. -/
theorem continuous_fixedPivotNormalTransitionMatrix_apply
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) (i j : {k : Fin m // k ∈ I}) :
    Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      fixedPivotNormalTransitionMatrix f I p.1 p.2 i j) := by
  unfold fixedPivotNormalTransitionMatrix
  apply continuous_finsetSum
  intro k _
  have hinv : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      pivotDerivativeGramInverseEntry f I i k p.1) :=
    (continuous_pivotDerivativeGramInverseEntry_on_cell f hf I i k).comp
      continuous_fst
  have hcoord : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      pivotDerivativeCoordinate f I k p.1) :=
    (VPSP.P2FixedPivotNormalGramContinuity.continuous_pivotDerivativeCoordinate
      f hf I k).comp continuous_fst
  have hframe : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      pivotNormalFrame f I p.1 j) :=
    (VPSP.P2FixedPivotNormalGramContinuity.continuous_borelNormalFrame_on_pivot
      f hf I j).comp continuous_fst
  have hDf : Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      (fderiv ℝ f p.2) (pivotNormalFrame f I p.1 j)) :=
    ((hf.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply hframe
  exact hinv.mul (hcoord.inner hDf)

/-- The fixed-pivot transition matrix is jointly continuous as a matrix. -/
theorem continuous_fixedPivotNormalTransitionMatrix
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) :
    Continuous (fun p : normalPivotCell f I × NSRSAmbient d =>
      fixedPivotNormalTransitionMatrix f I p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_fixedPivotNormalTransitionMatrix_apply f hf I i j

/-- At the centre itself the transition matrix is the identity.  Thus the
fixed-matrix formula has the same normalization as the canonical chart; the
remaining identification is an off-centre block-determinant calculation,
not an orientation choice. -/
theorem fixedPivotNormalTransitionMatrix_base
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) :
    fixedPivotNormalTransitionMatrix f I x x = 1 := by
  rw [show fixedPivotNormalTransitionMatrix f I x x =
      pivotDerivativeGramInverse f I x * pivotDerivativeGram f I x by
    ext i j
    simp only [fixedPivotNormalTransitionMatrix, Matrix.mul_apply,
      pivotDerivativeGramInverse, pivotDerivativeGram,
      pivotDerivativeGramEntry, pivotDerivativeCoordinate]]
  exact pivotDerivativeGram_inverse_mul_on_cell f I x x.property

/-- The ordinary scalar fixed-pivot determinant candidate. -/
def fixedPivotCanonicalDeterminant
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m)) :
    normalPivotCell f I × NSRSAmbient d → ℝ :=
  fun p => (fixedPivotNormalTransitionMatrix f I p.1 p.2).det

/-- The fixed-pivot determinant candidate is jointly continuous without any
extra atlas or radius assumption. -/
theorem continuous_fixedPivotCanonicalDeterminant
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 1 f)
    (I : Finset (Fin m)) :
    Continuous (fixedPivotCanonicalDeterminant f I) := by
  exact (continuous_fixedPivotNormalTransitionMatrix f hf I).matrix_det

theorem fixedPivotCanonicalDeterminant_base
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : normalPivotCell f I) :
    fixedPivotCanonicalDeterminant f I (x, x) = 1 := by
  simp [fixedPivotCanonicalDeterminant,
    fixedPivotNormalTransitionMatrix_base f I x]

/-- Centres simultaneously belonging to one literal stratum and one literal
normal-pivot cell.  Both proofs are retained so the restriction below uses
the exact existing canonical determinant and pivot matrix. -/
abbrev StratumPivotPiece
    (data : NSRSFibreSkeleton d m ι) (alpha : ι) (I : Finset (Fin m)) :=
  {x : NSRSAmbient d // x ∈ data.stratum alpha ∧
    x ∈ normalPivotCell data.forward I}

def StratumPivotPiece.toStratum
    {data : NSRSFibreSkeleton d m ι} {alpha : ι} {I : Finset (Fin m)}
    (x : StratumPivotPiece data alpha I) : data.stratum alpha :=
  ⟨x.1, x.2.1⟩

def StratumPivotPiece.toPivot
    {data : NSRSFibreSkeleton d m ι} {alpha : ι} {I : Finset (Fin m)}
    (x : StratumPivotPiece data alpha I) :
    normalPivotCell data.forward I :=
  ⟨x.1, x.2.2⟩

/-- The literal canonical determinant restricted to a fixed stratum/pivot
piece. -/
def restrictedCanonicalLocalCOVDeterminant
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) :
    StratumPivotPiece data alpha I × NSRSAmbient d → ℝ :=
  fun p => canonicalLocalCOVDeterminant data hclean alpha
    (p.1.toStratum, p.2)

/-- Exact pointwise algebraic middleware still needed after joint continuity
of every fixed matrix entry has been proved. -/
def HasFixedPivotCanonicalDeterminantIdentification
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m)) : Prop :=
  ∀ p : StratumPivotPiece data alpha I × NSRSAmbient d,
    restrictedCanonicalLocalCOVDeterminant data hclean alpha I p =
      fixedPivotCanonicalDeterminant data.forward I
        (p.1.toPivot, p.2)

/-- Once the remaining pointwise linear-algebra identity is supplied, joint
continuity of the *literal existing canonical determinant* follows on the
fixed stratum/pivot piece. -/
theorem continuous_restrictedCanonicalLocalCOVDeterminant_of_identification
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (I : Finset (Fin m))
    (hident : HasFixedPivotCanonicalDeterminantIdentification
      data hclean alpha I) :
    Continuous (restrictedCanonicalLocalCOVDeterminant
      data hclean alpha I) := by
  have hpivot : Continuous (fun p : StratumPivotPiece data alpha I ×
      NSRSAmbient d => (p.1.toPivot, p.2)) := by
    exact ((continuous_subtype_val.comp continuous_fst).subtype_mk
      (fun p => p.1.property.2)).prodMk continuous_snd
  exact ((continuous_fixedPivotCanonicalDeterminant data.forward
    (hclean.1.of_le (by norm_num)) I).comp hpivot).congr
      (fun p => (hident p).symm)

end

end VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925

#print axioms VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925.continuous_fixedPivotNormalTransitionMatrix_apply
#print axioms VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925.fixedPivotNormalTransitionMatrix_base
#print axioms VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925.continuous_fixedPivotCanonicalDeterminant
#print axioms VPSP.N1FixedPivotCanonicalDeterminantContinuity20260925.continuous_restrictedCanonicalLocalCOVDeterminant_of_identification
