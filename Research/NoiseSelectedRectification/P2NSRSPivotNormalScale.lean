import Research.NoiseSelectedRectification.P2NSRSDerivedNormalScale
import Research.NoiseSelectedRectification.P1CleanStratumBorelPivotAtlas

/-!
# Borel finite-minor ingredients for the NSR-S normal scale

The legacy normal lower scale is analytically sound but is expressed through
a pointwise inverse equivalence.  This module begins its replacement with
objects that have fixed finite coordinates on every Borel pivot-pattern cell.
It intentionally stops before claiming a variable-rank pseudoinverse is
measurable: the next node must use the positive determinant of the fixed Gram
matrix and an explicit adjugate/determinant formula.
-/

namespace VPSP.P2NSRSPivotNormalScale

open VPSP.P1CleanStratumBorelPivotAtlas
open VPSP.P1FiniteDimensionalSubmersionNormal
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1RectangularNormalGram
open VPSP.P2NSRSFibreSkeleton

noncomputable section

/-- Entrywise Borelness implies Borelness of a finite determinant.  Matrices
do not carry a default measurable-space instance in the current library, so
this finite Leibniz lemma is the appropriate explicit replacement. -/
private theorem measurable_det_of_entries {α n : Type*} [MeasurableSpace α]
    [Fintype n] [DecidableEq n] (M : α → Matrix n n ℝ)
    (hM : ∀ i j, Measurable (fun x => M x i j)) :
    Measurable (fun x => (M x).det) := by
  rw [show (fun x => (M x).det) = fun x =>
      ∑ σ : Equiv.Perm n, (σ.sign : ℝ) * ∏ i, M x (σ i) i by
    funext x
    exact Matrix.det_apply' (M x)]
  apply Finset.measurable_sum
  intro σ _
  exact measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ => hM (σ i) i)

/-- The derivative applied to one member of a fixed pivot-pattern normal
frame.  The frame is globally Borel, while its geometric normal-frame role is
asserted only on the corresponding pivot cell. -/
def pivotDerivativeCoordinate {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i : {j : Fin m // j ∈ I}) (x : NSRSAmbient d) : NSRSAmbient m :=
  fderiv ℝ f x (pivotNormalFrame f I x i)

/-- A fixed-coordinate Gram entry for the derivative on a pivot cell. -/
def pivotDerivativeGramEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i j : {k : Fin m // k ∈ I}) (x : NSRSAmbient d) : ℝ :=
  inner ℝ (pivotDerivativeCoordinate f I i x) (pivotDerivativeCoordinate f I j x)

/-- The whole finite Gram matrix on a prescribed pivot pattern.  Its index
type is fixed before `x` is considered, which is precisely what prevents a
variable-rank matrix object from concealing a choice. -/
def pivotDerivativeGram {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) :
    Matrix {j : Fin m // j ∈ I} {j : Fin m // j ∈ I} ℝ :=
  fun i j => pivotDerivativeGramEntry f I i j x

/-- The coordinate is Borel under the literal `C²` hypothesis.  This is the
first nontrivial finite-minor fact: it is derived from `DF` and the existing
Borel Gram--Schmidt frame, with no choice of a local inverse. -/
theorem measurable_pivotDerivativeCoordinate {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) (i : {j : Fin m // j ∈ I}) :
    Measurable (pivotDerivativeCoordinate f I i) := by
  unfold pivotDerivativeCoordinate pivotNormalFrame
  exact (hf.continuous_fderiv_apply (by norm_num)).measurable.comp
    (measurable_id.prodMk
      (measurable_borelNormalFrame_coordinate f (hf.of_le (by norm_num)) i.1))

/-- Every fixed finite Gram entry is Borel.  This is the measurable input to
the forthcoming determinant/adjugate construction on one pivot cell. -/
theorem measurable_pivotDerivativeGramEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) (i j : {k : Fin m // k ∈ I}) :
    Measurable (pivotDerivativeGramEntry f I i j) := by
  unfold pivotDerivativeGramEntry
  exact continuous_inner.measurable.comp
    ((measurable_pivotDerivativeCoordinate f hf I i).prodMk
      (measurable_pivotDerivativeCoordinate f hf I j))

/-- Matrix-valued Borelness is recorded entrywise because the current
Mathlib Borel hierarchy does not install a `MeasurableSpace` instance for
`Matrix I I ℝ`.  This is not a loss of information: the fixed index type is
finite, and the adjugate/determinant node consumes exactly these entries. -/
theorem measurable_pivotDerivativeGram_entry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) (i j : {k : Fin m // k ∈ I}) :
    Measurable (fun x => pivotDerivativeGram f I x i j) :=
  measurable_pivotDerivativeGramEntry f hf I i j

/-- The determinant of the fixed-pattern Gram matrix is Borel, proved by its
finite Leibniz expansion rather than by assigning an artificial measurable
space to matrices. -/
theorem measurable_pivotDerivativeGram_det {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) :
    Measurable (fun x => (pivotDerivativeGram f I x).det) := by
  classical
  exact measurable_det_of_entries (pivotDerivativeGram f I) fun i j =>
    measurable_pivotDerivativeGram_entry f hf I i j

/-- On a live pivot cell, the derivative images of the fixed normal frame are
linearly independent.  This is the geometric bridge for the finite Gram
matrix: the frame is independent by orthonormality, and its span is the
orthogonal complement of `ker DF`; hence restricting `DF` to that span cannot
create a nontrivial linear relation. -/
theorem linearIndependent_pivotDerivativeCoordinate_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    LinearIndependent ℝ (fun i : {j : Fin m // j ∈ I} =>
      pivotDerivativeCoordinate f I i x) := by
  have hframe : LinearIndependent ℝ (pivotNormalFrame f I x) :=
    (pivotNormalFrame_orthonormal_on_cell f I x hx).linearIndependent
  have hspan : Submodule.span ℝ (Set.range (pivotNormalFrame f I x)) =
      submersionNormalSpace f x :=
    span_pivotNormalFrame_eq_submersionNormalSpace_on_cell f I x hx
  have hdisjoint : Disjoint (Submodule.span ℝ (Set.range (pivotNormalFrame f I x)))
      (fderiv ℝ f x).toLinearMap.ker := by
    rw [hspan, submersionNormalSpace, canonicalNormalSpace]
    exact (LinearMap.ker (fderiv ℝ f x).toLinearMap).orthogonal_disjoint.symm
  have himages := hframe.map hdisjoint
  simpa [Function.comp_def, pivotDerivativeCoordinate] using himages

/-- The fixed-pivot derivative Gram is positive definite exactly on the
geometric cell where its frame is a normal frame.  No assertion is made on
the complement, where the total Borel frame need not have the right rank. -/
theorem posDef_pivotDerivativeGram_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    (pivotDerivativeGram f I x).PosDef := by
  change Matrix.PosDef (Matrix.gram ℝ (fun i : {j : Fin m // j ∈ I} =>
    pivotDerivativeCoordinate f I i x))
  exact Matrix.posDef_gram_of_linearIndependent
    (linearIndependent_pivotDerivativeCoordinate_on_cell f I x hx)

/-- The positive determinant is the non-singularity certificate required by
the adjugate-over-determinant inverse.  It is deliberately local to the
selected Borel pivot cell. -/
theorem pivotDerivativeGram_det_pos_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    0 < (pivotDerivativeGram f I x).det :=
  (posDef_pivotDerivativeGram_on_cell f I x hx).det_pos

/-- One coordinate of the fixed-pattern adjugate.  The formula avoids an
opaque matrix inverse and remains total at vanishing determinant. -/
def pivotDerivativeGramAdjugateEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i j : {k : Fin m // k ∈ I}) (x : NSRSAmbient d) : ℝ :=
  (pivotDerivativeGram f I x).adjugate i j

theorem measurable_pivotDerivativeGramAdjugateEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) (i j : {k : Fin m // k ∈ I}) :
    Measurable (pivotDerivativeGramAdjugateEntry f I i j) := by
  classical
  rw [show pivotDerivativeGramAdjugateEntry f I i j = fun x =>
      ((pivotDerivativeGram f I x).updateRow j (Pi.single i 1)).det by
    funext x
    exact Matrix.adjugate_apply (pivotDerivativeGram f I x) i j]
  apply measurable_det_of_entries
  intro a b
  by_cases ha : a = j
  · simp [ha]
  · simpa [Matrix.updateRow_apply, ha] using
      measurable_pivotDerivativeGram_entry f hf I a b

/-- The entrywise adjugate-over-determinant inverse.  It is set to zero on
the singular locus, so its Borelness is global; geometric inverse claims are
made only after positive-determinant hypotheses are proved on a pivot cell. -/
def pivotDerivativeGramInverseEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i j : {k : Fin m // k ∈ I}) (x : NSRSAmbient d) : ℝ :=
  if (pivotDerivativeGram f I x).det = 0 then 0 else
    pivotDerivativeGramAdjugateEntry f I i j x / (pivotDerivativeGram f I x).det

/-- Assemble the entrywise inverse into a fixed finite matrix.  Its total
definition makes the Borel construction meaningful away from live cells;
the next theorem identifies it with the genuine matrix inverse precisely
where the determinant certificate is available. -/
def pivotDerivativeGramInverse {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) :
    Matrix {j : Fin m // j ∈ I} {j : Fin m // j ∈ I} ℝ :=
  fun i j => pivotDerivativeGramInverseEntry f I i j x

theorem measurable_pivotDerivativeGramInverseEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) (i j : {k : Fin m // k ∈ I}) :
    Measurable (pivotDerivativeGramInverseEntry f I i j) := by
  let hdet := measurable_pivotDerivativeGram_det f hf I
  apply Measurable.ite ((measurableSet_singleton 0).preimage hdet)
  · exact measurable_const
  · exact (measurable_pivotDerivativeGramAdjugateEntry f hf I i j).div hdet

/-- One Euclidean output coordinate of a fixed-frame derivative image.  The
`ofLp` coordinates are used only for finite Cramer's-rule algebra; no output
basis is chosen pointwise. -/
def pivotDerivativeOutputCoordinate {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i : {j : Fin m // j ∈ I}) (k : Fin m) (x : NSRSAmbient d) : ℝ :=
  (pivotDerivativeCoordinate f I i x).ofLp k

theorem measurable_pivotDerivativeOutputCoordinate {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) (i : {j : Fin m // j ∈ I}) (k : Fin m) :
    Measurable (pivotDerivativeOutputCoordinate f I i k) := by
  unfold pivotDerivativeOutputCoordinate
  change Measurable (fun x => ((EuclideanSpace.equiv (Fin m) ℝ)
    (pivotDerivativeCoordinate f I i x)) k)
  exact (continuous_apply k).measurable.comp
    ((EuclideanSpace.equiv (Fin m) ℝ).continuous.measurable.comp
      (measurable_pivotDerivativeCoordinate f hf I i))

/-- The fixed Euclidean output coordinates recover exactly the Gram entry.
This is the componentwise `V^*V` identity needed by the Cramer's-rule
left-inverse calculation. -/
theorem sum_pivotDerivativeOutputCoordinate_mul_eq_GramEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i j : {k : Fin m // k ∈ I}) (x : NSRSAmbient d) :
    (∑ k : Fin m, pivotDerivativeOutputCoordinate f I i k x *
      pivotDerivativeOutputCoordinate f I j k x) =
      pivotDerivativeGram f I x i j := by
  unfold pivotDerivativeOutputCoordinate pivotDerivativeGram pivotDerivativeGramEntry
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- The rectangular coordinate matrix of the derivative-image family.  Its
row index is the fixed ambient residual coordinate and its column index is
the fixed pivot pattern. -/
def pivotDerivativeCoordinateMatrix {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) :
    Matrix (Fin m) {j : Fin m // j ∈ I} ℝ :=
  fun k i => pivotDerivativeOutputCoordinate f I i k x

/-- Componentwise, the transpose-times-coordinate matrix is exactly the
fixed derivative Gram. -/
theorem pivotDerivativeCoordinateMatrix_transpose_mul {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) :
    (pivotDerivativeCoordinateMatrix f I x).transpose *
      pivotDerivativeCoordinateMatrix f I x = pivotDerivativeGram f I x := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pivotDerivativeCoordinateMatrix]
  exact sum_pivotDerivativeOutputCoordinate_mul_eq_GramEntry f I i j x

/-- A coordinate of the explicit fixed-frame left inverse
`(V^*V)^{-1}V^*`.  This expression is total off a live pivot cell, while the
left-inverse identity is asserted only after the positive-Gram proof. -/
def pivotDerivativeLeftInverseEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i : {j : Fin m // j ∈ I}) (k : Fin m) (x : NSRSAmbient d) : ℝ :=
  ∑ j : {l : Fin m // l ∈ I},
    pivotDerivativeGramInverseEntry f I i j x * pivotDerivativeOutputCoordinate f I j k x

/-- The full finite Cramer left-inverse matrix.  It is intentionally kept as
an ordinary fixed matrix, so all subsequent identities are finite algebra. -/
def pivotDerivativeLeftInverseMatrix {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) :
    Matrix {j : Fin m // j ∈ I} (Fin m) ℝ :=
  pivotDerivativeGramInverse f I x * (pivotDerivativeCoordinateMatrix f I x).transpose

theorem pivotDerivativeLeftInverseMatrix_apply {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i : {j : Fin m // j ∈ I}) (k : Fin m) (x : NSRSAmbient d) :
    pivotDerivativeLeftInverseMatrix f I x i k =
      pivotDerivativeLeftInverseEntry f I i k x := by
  simp only [pivotDerivativeLeftInverseMatrix, pivotDerivativeLeftInverseEntry,
    Matrix.mul_apply, Matrix.transpose_apply, pivotDerivativeCoordinateMatrix,
    pivotDerivativeGramInverse]

theorem measurable_pivotDerivativeLeftInverseEntry {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) (i : {j : Fin m // j ∈ I}) (k : Fin m) :
    Measurable (pivotDerivativeLeftInverseEntry f I i k) := by
  classical
  unfold pivotDerivativeLeftInverseEntry
  apply Finset.measurable_sum Finset.univ
  intro j _
  exact (measurable_pivotDerivativeGramInverseEntry f hf I i j).mul
    (measurable_pivotDerivativeOutputCoordinate f hf I j k)

/-- The finite entrywise mass of the left inverse.  This is the correct
finite-coordinate object for a direct triangle-inequality lower bound; in
particular it contains the derivative coordinates missing from a bare
`G^{-1}` entry mass. -/
def pivotDerivativeLeftInverseEntryMass {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) : ℝ :=
  ∑ i : {j : Fin m // j ∈ I}, ∑ k : Fin m,
    |pivotDerivativeLeftInverseEntry f I i k x|

theorem measurable_pivotDerivativeLeftInverseEntryMass {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) :
    Measurable (pivotDerivativeLeftInverseEntryMass f I) := by
  classical
  unfold pivotDerivativeLeftInverseEntryMass
  apply Finset.measurable_sum Finset.univ
  intro i _
  apply Finset.measurable_sum Finset.univ
  intro k _
  exact continuous_abs.measurable.comp
    (measurable_pivotDerivativeLeftInverseEntry f hf I i k)

/-- A coordinate-level size certificate for the explicit inverse.  Unlike an
operator norm on a varying normal space, this is a finite sum on a fixed
pivot type, so it can be glued across pivot cells without a hidden choice. -/
def pivotDerivativeGramInverseEntryMass {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) : ℝ :=
  ∑ i : {j : Fin m // j ∈ I}, ∑ j : {k : Fin m // k ∈ I},
    |pivotDerivativeGramInverseEntry f I i j x|

theorem measurable_pivotDerivativeGramInverseEntryMass {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) :
    Measurable (pivotDerivativeGramInverseEntryMass f I) := by
  classical
  unfold pivotDerivativeGramInverseEntryMass
  apply Finset.measurable_sum Finset.univ
  intro i _
  apply Finset.measurable_sum Finset.univ
  intro j _
  exact continuous_abs.measurable.comp
    (measurable_pivotDerivativeGramInverseEntry f hf I i j)

/-- Mask a fixed-pattern inverse-size certificate by its own Borel pivot
cell.  Only this matching cell contributes at a point. -/
def pivotDerivativeGramInverseEntryMassOnCell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m)) :
    NSRSAmbient d → ℝ :=
  (normalPivotCell f I).indicator (pivotDerivativeGramInverseEntryMass f I)

theorem measurable_pivotDerivativeGramInverseEntryMassOnCell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) :
    Measurable (pivotDerivativeGramInverseEntryMassOnCell f I) := by
  unfold pivotDerivativeGramInverseEntryMassOnCell
  exact (measurable_pivotDerivativeGramInverseEntryMass f hf I).indicator
    (measurableSet_normalPivotCell f (hf.of_le (by norm_num)) I)

/-- The finite pivot-pattern partition turns the fixed-coordinate inverse
certificates into one global Borel scalar.  This is a literal finite sum,
not a measurable-pseudoinverse axiom. -/
def gluedPivotDerivativeGramInverseEntryMass {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) : ℝ :=
  ∑ I : Finset (Fin m), pivotDerivativeGramInverseEntryMassOnCell f I x

theorem measurable_gluedPivotDerivativeGramInverseEntryMass {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f) :
    Measurable (gluedPivotDerivativeGramInverseEntryMass f) := by
  classical
  unfold gluedPivotDerivativeGramInverseEntryMass
  apply Finset.measurable_sum Finset.univ
  intro I _
  exact measurable_pivotDerivativeGramInverseEntryMassOnCell f hf I

/-- A global positive Borel candidate scale derived entirely from the finite
pivot partition.  Its operator lower-bound calibration is deliberately a
separate theorem: positivity/Borelness alone must not be advertised as that
calibration. -/
def gluedPivotDerivativeBorelScale {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) : ℝ :=
  (1 + gluedPivotDerivativeGramInverseEntryMass f x)⁻¹

theorem measurable_gluedPivotDerivativeBorelScale {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f) :
    Measurable (gluedPivotDerivativeBorelScale f) := by
  unfold gluedPivotDerivativeBorelScale
  exact (measurable_const.add
    (measurable_gluedPivotDerivativeGramInverseEntryMass f hf)).inv

/-- The entry-mass is nonnegative before and after gluing.  The proof exposes
the only order input: absolute values and the literal disjoint-cell
indicator, rather than any spectral compactness argument. -/
theorem pivotDerivativeGramInverseEntryMass_nonneg {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) :
    0 ≤ pivotDerivativeGramInverseEntryMass f I x := by
  unfold pivotDerivativeGramInverseEntryMass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gluedPivotDerivativeGramInverseEntryMass_nonneg {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) :
    0 ≤ gluedPivotDerivativeGramInverseEntryMass f x := by
  unfold gluedPivotDerivativeGramInverseEntryMass pivotDerivativeGramInverseEntryMassOnCell
  exact Finset.sum_nonneg fun I _ => Set.indicator_nonneg
    (fun y _ => pivotDerivativeGramInverseEntryMass_nonneg f I y) x

/-- On its own pivot cell the glued finite sum reduces to the matching
fixed-pattern certificate.  This is the exact partition fact required before
any cellwise lower-bound estimate may be passed to the global scale. -/
theorem gluedPivotDerivativeGramInverseEntryMass_eq_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    gluedPivotDerivativeGramInverseEntryMass f x =
      pivotDerivativeGramInverseEntryMass f I x := by
  have hnot : ∀ J : Finset (Fin m), J ≠ I → x ∉ normalPivotCell f J := by
    intro J hJI hxJ
    apply hJI
    exact hxJ.symm.trans hx
  unfold gluedPivotDerivativeGramInverseEntryMass
  rw [Finset.sum_eq_single I]
  · exact Set.indicator_of_mem hx _
  · intro J _ hJI
    exact Set.indicator_of_notMem (hnot J hJI) _
  · simp

theorem gluedPivotDerivativeBorelScale_pos {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) :
    0 < gluedPivotDerivativeBorelScale f x := by
  unfold gluedPivotDerivativeBorelScale
  apply inv_pos.mpr
  linarith [gluedPivotDerivativeGramInverseEntryMass_nonneg f x]

/-- On a nonsingular pivot Gram, the total Borel matrix is exactly the usual
matrix inverse.  This theorem is the algebraic justification for using the
entrywise formula rather than an opaque point-dependent inverse. -/
theorem pivotDerivativeGramInverse_eq_inv_of_det_ne_zero {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hdet : (pivotDerivativeGram f I x).det ≠ 0) :
    pivotDerivativeGramInverse f I x = (pivotDerivativeGram f I x)⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  ext i j
  simp [pivotDerivativeGramInverse, pivotDerivativeGramInverseEntry,
    pivotDerivativeGramAdjugateEntry, hdet, div_eq_mul_inv, mul_comm]

/-- Therefore the explicit Borel inverse satisfies the left inverse identity
on every live pivot cell. -/
theorem pivotDerivativeGram_mul_inverse_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    pivotDerivativeGram f I x * pivotDerivativeGramInverse f I x = 1 := by
  rw [pivotDerivativeGramInverse_eq_inv_of_det_ne_zero f I x
    (pivotDerivativeGram_det_pos_on_cell f I x hx).ne']
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (pivotDerivativeGram_det_pos_on_cell f I x hx).ne')

/-- The corresponding right inverse identity is kept separately because the
quantitative node applies it to `G * c` in fixed frame coordinates. -/
theorem pivotDerivativeGram_inverse_mul_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    pivotDerivativeGramInverse f I x * pivotDerivativeGram f I x = 1 := by
  rw [pivotDerivativeGramInverse_eq_inv_of_det_ne_zero f I x
    (pivotDerivativeGram_det_pos_on_cell f I x hx).ne']
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (pivotDerivativeGram_det_pos_on_cell f I x hx).ne')

/-- The Cramer matrix is a literal left inverse of the fixed derivative
coordinate matrix on its live pivot cell. -/
theorem pivotDerivativeLeftInverseMatrix_mul_coordinateMatrix_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    pivotDerivativeLeftInverseMatrix f I x * pivotDerivativeCoordinateMatrix f I x = 1 := by
  unfold pivotDerivativeLeftInverseMatrix
  rw [Matrix.mul_assoc, pivotDerivativeCoordinateMatrix_transpose_mul]
  exact pivotDerivativeGram_inverse_mul_on_cell f I x hx

/-- Coefficient reconstruction is now a direct finite-matrix consequence of
the live-cell left-inverse identity. -/
theorem pivotDerivativeLeftInverseMatrix_mulVec_coordinateMatrix_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I)
    (c : {j : Fin m // j ∈ I} → ℝ) :
    Matrix.mulVec (pivotDerivativeLeftInverseMatrix f I x)
      (Matrix.mulVec (pivotDerivativeCoordinateMatrix f I x) c) = c := by
  rw [Matrix.mulVec_mulVec,
    pivotDerivativeLeftInverseMatrix_mul_coordinateMatrix_on_cell f I x hx]
  simp

/-- Multiplying the coordinate matrix by a coefficient vector gives the
literal Euclidean coordinates of the corresponding derivative-image sum. -/
theorem pivotDerivativeCoordinateMatrix_mulVec_apply {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (c : {j : Fin m // j ∈ I} → ℝ) (k : Fin m) :
    Matrix.mulVec (pivotDerivativeCoordinateMatrix f I x) c k =
      (∑ i, c i • pivotDerivativeCoordinate f I i x).ofLp k := by
  simp [pivotDerivativeCoordinateMatrix, Matrix.mulVec, dotProduct,
    pivotDerivativeOutputCoordinate, mul_comm]

/-- The Cramer left inverse reconstructs coefficients from the genuine
derivative-image vector, expressed only in the fixed Euclidean output
coordinates. -/
theorem pivotDerivativeLeftInverseMatrix_reconstruct_derivativeSum_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I)
    (c : {j : Fin m // j ∈ I} → ℝ) :
    Matrix.mulVec (pivotDerivativeLeftInverseMatrix f I x)
      (fun k => (∑ i, c i • pivotDerivativeCoordinate f I i x).ofLp k) = c := by
  have hcoordinate : (fun k => (∑ i, c i • pivotDerivativeCoordinate f I i x).ofLp k) =
      Matrix.mulVec (pivotDerivativeCoordinateMatrix f I x) c := by
    funext k
    exact (pivotDerivativeCoordinateMatrix_mulVec_apply f I x c k).symm
  rw [hcoordinate]
  exact pivotDerivativeLeftInverseMatrix_mulVec_coordinateMatrix_on_cell f I x hx c

/-- Every fixed Euclidean output coordinate is controlled by the ambient
norm.  This is the only analytic inequality used in the Cramer calibration;
the remaining estimates are finite sums of absolute values. -/
theorem abs_pivotDerivativeOutputCoordinate_le_norm {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (i : {j : Fin m // j ∈ I}) (k : Fin m) (x : NSRSAmbient d) :
    |pivotDerivativeOutputCoordinate f I i k x| ≤
      ‖pivotDerivativeCoordinate f I i x‖ := by
  rw [show pivotDerivativeOutputCoordinate f I i k x =
      inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ k)
        (pivotDerivativeCoordinate f I i x) by
    simpa [pivotDerivativeOutputCoordinate] using
      (EuclideanSpace.inner_single_left (𝕜 := ℝ) k 1
        (pivotDerivativeCoordinate f I i x)).symm]
  simpa using abs_real_inner_le_norm (EuclideanSpace.basisFun (Fin m) ℝ k)
    (pivotDerivativeCoordinate f I i x)

/-- A standard Euclidean coordinate is bounded by the Euclidean norm.  Keeping
this as a separate lemma makes the Cramer estimate independent of how the
derivative-image vector was assembled. -/
theorem abs_euclideanCoordinate_le_norm {m : ℕ}
    (y : NSRSAmbient m) (k : Fin m) :
    |y.ofLp k| ≤ ‖y‖ := by
  rw [show y.ofLp k = inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ k) y by
    simpa using (EuclideanSpace.inner_single_left (𝕜 := ℝ) k 1 y).symm]
  simpa using abs_real_inner_le_norm (EuclideanSpace.basisFun (Fin m) ℝ k) y

/-- Each frame coefficient is controlled by the corresponding Cramer row and
the norm of the actual derivative-image sum. -/
theorem abs_pivotCoefficient_le_leftInverseRow_mul_norm_derivativeSum_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I)
    (c : {j : Fin m // j ∈ I} → ℝ) (i : {j : Fin m // j ∈ I}) :
    |c i| ≤ (∑ k : Fin m, |pivotDerivativeLeftInverseEntry f I i k x|) *
      ‖∑ j, c j • pivotDerivativeCoordinate f I j x‖ := by
  let y : NSRSAmbient m := ∑ j, c j • pivotDerivativeCoordinate f I j x
  have hreconstruct :=
    pivotDerivativeLeftInverseMatrix_reconstruct_derivativeSum_on_cell f I x hx c
  have hcoordinate : Matrix.mulVec (pivotDerivativeLeftInverseMatrix f I x)
      (fun k => y.ofLp k) i = c i := by
    simpa [y] using congrFun hreconstruct i
  rw [← hcoordinate, Matrix.mulVec, dotProduct]
  calc
    |∑ k, pivotDerivativeLeftInverseMatrix f I x i k * y.ofLp k| ≤
        ∑ k, |pivotDerivativeLeftInverseMatrix f I x i k * y.ofLp k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |pivotDerivativeLeftInverseEntry f I i k x| * |y.ofLp k| := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pivotDerivativeLeftInverseMatrix_apply, abs_mul]
    _ ≤ ∑ k, |pivotDerivativeLeftInverseEntry f I i k x| * ‖y‖ := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (abs_euclideanCoordinate_le_norm y k) (abs_nonneg _)
    _ = (∑ k : Fin m, |pivotDerivativeLeftInverseEntry f I i k x|) * ‖y‖ := by
      rw [Finset.sum_mul]

/-- Summing the row bounds gives a direct finite-coordinate lower-bound
certificate.  No operator norm or spectral minimization over a varying
subspace is used. -/
theorem sum_abs_pivotCoefficient_le_leftInverseMass_mul_norm_derivativeSum_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I)
    (c : {j : Fin m // j ∈ I} → ℝ) :
    (∑ i, |c i|) ≤ pivotDerivativeLeftInverseEntryMass f I x *
      ‖∑ j, c j • pivotDerivativeCoordinate f I j x‖ := by
  calc
    (∑ i, |c i|) ≤ ∑ i, (∑ k : Fin m, |pivotDerivativeLeftInverseEntry f I i k x|) *
        ‖∑ j, c j • pivotDerivativeCoordinate f I j x‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact abs_pivotCoefficient_le_leftInverseRow_mul_norm_derivativeSum_on_cell f I x hx c i
    _ = pivotDerivativeLeftInverseEntryMass f I x *
        ‖∑ j, c j • pivotDerivativeCoordinate f I j x‖ := by
      rw [pivotDerivativeLeftInverseEntryMass, Finset.sum_mul]

/-- The orthonormal pivot frame turns the coefficient certificate into a
normal-direction estimate.  This is deliberately a triangle bound rather
than an optimized singular-value estimate: its advantage is that its Borel
coefficient is a literal finite expression. -/
theorem norm_pivotFrameCombination_le_leftInverseMass_mul_norm_derivativeSum_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I)
    (c : {j : Fin m // j ∈ I} → ℝ) :
    ‖∑ i, c i • pivotNormalFrame f I x i‖ ≤
      pivotDerivativeLeftInverseEntryMass f I x *
        ‖∑ i, c i • pivotDerivativeCoordinate f I i x‖ := by
  calc
    ‖∑ i, c i • pivotNormalFrame f I x i‖ ≤
        ∑ i, ‖c i • pivotNormalFrame f I x i‖ := norm_sum_le _ _
    _ = ∑ i, |c i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs,
        (pivotNormalFrame_orthonormal_on_cell f I x hx).norm_eq_one]
      simp
    _ ≤ pivotDerivativeLeftInverseEntryMass f I x *
        ‖∑ i, c i • pivotDerivativeCoordinate f I i x‖ :=
      sum_abs_pivotCoefficient_le_leftInverseMass_mul_norm_derivativeSum_on_cell f I x hx c

/-- The local finite Cramer scale gives an actual lower bound for `DF` on
the true normal space.  It is conservative by construction, but it is
positive and made solely from Borel finite-pivot data. -/
theorem pivotDerivativeCramerScale_mul_norm_le_fderiv_on_normal_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I)
    (u : NSRSAmbient d) (hu : u ∈ submersionNormalSpace f x) :
    (1 + pivotDerivativeLeftInverseEntryMass f I x)⁻¹ * ‖u‖ ≤
      ‖fderiv ℝ f x u‖ := by
  have hspan : u ∈ Submodule.span ℝ (Set.range (pivotNormalFrame f I x)) := by
    rw [span_pivotNormalFrame_eq_submersionNormalSpace_on_cell f I x hx]
    exact hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hframe := norm_pivotFrameCombination_le_leftInverseMass_mul_norm_derivativeSum_on_cell
    f I x hx c
  have hderiv : fderiv ℝ f x (∑ i, c i • pivotNormalFrame f I x i) =
      ∑ i, c i • pivotDerivativeCoordinate f I i x := by
    simp [pivotDerivativeCoordinate]
  have hnormal : ‖u‖ ≤ pivotDerivativeLeftInverseEntryMass f I x * ‖fderiv ℝ f x u‖ := by
    calc
      ‖u‖ = ‖∑ i, c i • pivotNormalFrame f I x i‖ := congrArg norm hc.symm
      _ ≤ pivotDerivativeLeftInverseEntryMass f I x *
          ‖∑ i, c i • pivotDerivativeCoordinate f I i x‖ := hframe
      _ = pivotDerivativeLeftInverseEntryMass f I x * ‖fderiv ℝ f x u‖ := by
        rw [← hderiv, hc]
  have hmass : 0 ≤ pivotDerivativeLeftInverseEntryMass f I x := by
    unfold pivotDerivativeLeftInverseEntryMass
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    (1 + pivotDerivativeLeftInverseEntryMass f I x)⁻¹ * ‖u‖ ≤
        (1 + pivotDerivativeLeftInverseEntryMass f I x)⁻¹ *
          (pivotDerivativeLeftInverseEntryMass f I x * ‖fderiv ℝ f x u‖) :=
      mul_le_mul_of_nonneg_left hnormal (inv_nonneg.mpr (by linarith))
    _ = ((1 + pivotDerivativeLeftInverseEntryMass f I x)⁻¹ *
        pivotDerivativeLeftInverseEntryMass f I x) * ‖fderiv ℝ f x u‖ := by ring
    _ ≤ 1 * ‖fderiv ℝ f x u‖ := by
      apply mul_le_mul_of_nonneg_right
      · exact inv_mul_le_one_of_le₀ (by linarith) (by linarith)
      · exact norm_nonneg _
    _ = ‖fderiv ℝ f x u‖ := one_mul _

/-- Mask the Cramer row mass by its own Borel pivot cell.  The cells form a
finite disjoint partition, so this is a physical finite allocation rather
than a hidden selection of an inverse. -/
def pivotDerivativeLeftInverseEntryMassOnCell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m)) :
    NSRSAmbient d → ℝ :=
  (normalPivotCell f I).indicator (pivotDerivativeLeftInverseEntryMass f I)

theorem measurable_pivotDerivativeLeftInverseEntryMassOnCell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f)
    (I : Finset (Fin m)) :
    Measurable (pivotDerivativeLeftInverseEntryMassOnCell f I) := by
  unfold pivotDerivativeLeftInverseEntryMassOnCell
  exact (measurable_pivotDerivativeLeftInverseEntryMass f hf I).indicator
    (measurableSet_normalPivotCell f (hf.of_le (by norm_num)) I)

/-- Global finite Cramer mass, glued from the matching pivot cell. -/
def gluedPivotDerivativeLeftInverseEntryMass {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) : ℝ :=
  ∑ I : Finset (Fin m), pivotDerivativeLeftInverseEntryMassOnCell f I x

theorem measurable_gluedPivotDerivativeLeftInverseEntryMass {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f) :
    Measurable (gluedPivotDerivativeLeftInverseEntryMass f) := by
  classical
  unfold gluedPivotDerivativeLeftInverseEntryMass
  apply Finset.measurable_sum Finset.univ
  intro I _
  exact measurable_pivotDerivativeLeftInverseEntryMassOnCell f hf I

theorem pivotDerivativeLeftInverseEntryMass_nonneg {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) :
    0 ≤ pivotDerivativeLeftInverseEntryMass f I x := by
  unfold pivotDerivativeLeftInverseEntryMass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gluedPivotDerivativeLeftInverseEntryMass_nonneg {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) :
    0 ≤ gluedPivotDerivativeLeftInverseEntryMass f x := by
  unfold gluedPivotDerivativeLeftInverseEntryMass pivotDerivativeLeftInverseEntryMassOnCell
  exact Finset.sum_nonneg fun I _ => Set.indicator_nonneg
    (fun y _ => pivotDerivativeLeftInverseEntryMass_nonneg f I y) x

theorem gluedPivotDerivativeLeftInverseEntryMass_eq_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    gluedPivotDerivativeLeftInverseEntryMass f x =
      pivotDerivativeLeftInverseEntryMass f I x := by
  have hnot : ∀ J : Finset (Fin m), J ≠ I → x ∉ normalPivotCell f J := by
    intro J hJI hxJ
    apply hJI
    exact hxJ.symm.trans hx
  unfold gluedPivotDerivativeLeftInverseEntryMass
  rw [Finset.sum_eq_single I]
  · exact Set.indicator_of_mem hx _
  · intro J _ hJI
    exact Set.indicator_of_notMem (hnot J hJI) _
  · simp

/-- The Borel normal scale actually used by the promoted NSR-S route.  It is
the globally glued version of the Cramer lower bound, not the older
choice-dependent inverse-equivalence scale. -/
def gluedPivotDerivativeCramerScale {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) : ℝ :=
  (1 + gluedPivotDerivativeLeftInverseEntryMass f x)⁻¹

theorem measurable_gluedPivotDerivativeCramerScale {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f) :
    Measurable (gluedPivotDerivativeCramerScale f) := by
  unfold gluedPivotDerivativeCramerScale
  exact (measurable_const.add
    (measurable_gluedPivotDerivativeLeftInverseEntryMass f hf)).inv

theorem gluedPivotDerivativeCramerScale_pos {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) :
    0 < gluedPivotDerivativeCramerScale f x := by
  unfold gluedPivotDerivativeCramerScale
  apply inv_pos.mpr
  linarith [gluedPivotDerivativeLeftInverseEntryMass_nonneg f x]

theorem gluedPivotDerivativeCramerScale_eq_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    gluedPivotDerivativeCramerScale f x =
      (1 + pivotDerivativeLeftInverseEntryMass f I x)⁻¹ := by
  unfold gluedPivotDerivativeCramerScale
  rw [gluedPivotDerivativeLeftInverseEntryMass_eq_on_cell f I x hx]

/-- The Borel finite-pivot scale retains the actual normal derivative lower
bound on every live cell. -/
theorem gluedPivotDerivativeCramerScale_mul_norm_le_fderiv_on_normal_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I)
    (u : NSRSAmbient d) (hu : u ∈ submersionNormalSpace f x) :
    gluedPivotDerivativeCramerScale f x * ‖u‖ ≤ ‖fderiv ℝ f x u‖ := by
  rw [gluedPivotDerivativeCramerScale_eq_on_cell f I x hx]
  exact pivotDerivativeCramerScale_mul_norm_le_fderiv_on_normal_on_cell f I x hx u hu

/-- The inverse therefore reconstructs a fixed coefficient vector from its
Gram image on the live cell.  This is the exact algebraic half of the later
quadratic-form lower-bound proof. -/
theorem pivotDerivativeGramInverse_mulVec_gram_mulVec_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I)
    (c : {j : Fin m // j ∈ I} → ℝ) :
    Matrix.mulVec (pivotDerivativeGramInverse f I x)
      (Matrix.mulVec (pivotDerivativeGram f I x) c) = c := by
  rw [Matrix.mulVec_mulVec]
  rw [pivotDerivativeGram_inverse_mul_on_cell f I x hx]
  simp

/-- The Gram quadratic form is exactly the squared ambient norm of the
derivative image of a fixed normal-frame coefficient vector. -/
theorem pivotDerivativeGram_quadratic_eq_norm_sq {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (c : {j : Fin m // j ∈ I} → ℝ) :
    dotProduct c (Matrix.mulVec (pivotDerivativeGram f I x) c) =
      ‖∑ i, c i • pivotDerivativeCoordinate f I i x‖ ^ 2 := by
  change dotProduct c (Matrix.mulVec (Matrix.gram ℝ (fun i : {j : Fin m // j ∈ I} =>
    pivotDerivativeCoordinate f I i x)) c) = _
  simpa using Matrix.star_dotProduct_gram_mulVec
    (𝕜 := ℝ) (v := fun i : {j : Fin m // j ∈ I} =>
      pivotDerivativeCoordinate f I i x) c c

/-- The fixed Borel pivot frame, viewed in the true normal subspace.  The
membership proof is derived from the already-certified spanning equality;
there is no pointwise choice of an inverse or of a variable-rank basis. -/
def pivotNormalFrameSubtype {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    {i : Fin m // i ∈ I} → submersionNormalSpace f x :=
  fun i => ⟨pivotNormalFrame f I x i, by
    rw [← span_pivotNormalFrame_eq_submersionNormalSpace_on_cell f I x hx]
    exact Submodule.subset_span ⟨i, rfl⟩⟩

/-- On its live pivot cell this subtype-valued family is still orthonormal. -/
theorem orthonormal_pivotNormalFrameSubtype_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    Orthonormal ℝ (pivotNormalFrameSubtype f I x hx) := by
  change Orthonormal ℝ (pivotNormalFrame f I x)
  exact pivotNormalFrame_orthonormal_on_cell f I x hx

/-- The live fixed frame spans the entire intrinsic normal subspace. -/
theorem span_pivotNormalFrameSubtype_eq_top_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    Submodule.span ℝ (Set.range (pivotNormalFrameSubtype f I x hx)) = ⊤ := by
  apply (Submodule.span_range_subtype_eq_top_iff (submersionNormalSpace f x) _).mpr
  exact span_pivotNormalFrame_eq_submersionNormalSpace_on_cell f I x hx

/-- The cell's measurable orthonormal frame promoted to an actual normal
basis.  This basis is used only pointwise to identify a determinant, not as
a differentiable normal-bundle trivialization. -/
def pivotNormalFrameBasis {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    OrthonormalBasis {i : Fin m // i ∈ I} ℝ (submersionNormalSpace f x) :=
  OrthonormalBasis.mk (orthonormal_pivotNormalFrameSubtype_on_cell f I x hx)
    (by rw [span_pivotNormalFrameSubtype_eq_top_on_cell f I x hx])

theorem pivotNormalFrameBasis_apply {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I)
    (i : {j : Fin m // j ∈ I}) :
    pivotNormalFrameBasis f I x hx i = pivotNormalFrameSubtype f I x hx i := by
  simp [pivotNormalFrameBasis]

/-- The square of the intrinsic normal Gram equals the determinant of the
fixed-frame derivative Gram on a live cell.  This is the decisive bridge from
the frame-free NSR-S denominator to a finite Borel determinant formula. -/
theorem normalGram_sq_eq_pivotDerivativeGram_det_on_cell {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (I : Finset (Fin m))
    (x : NSRSAmbient d) (hx : x ∈ normalPivotCell f I) :
    (normalGramFactor (submersionNormalRestriction f x)) ^ 2 =
      (pivotDerivativeGram f I x).det := by
  have h := LinearMap.normDet_sq_eq_det_gram
    (submersionNormalRestriction f x).toLinearMap
    (pivotNormalFrameBasis f I x hx)
  change (submersionNormalRestriction f x).toLinearMap.normDet ^ 2 = _
  have hreal : (submersionNormalRestriction f x).toLinearMap.normDet ^ 2 =
      (Matrix.gram ℝ (fun i => (submersionNormalRestriction f x)
        (pivotNormalFrameBasis f I x hx i))).det := by
    exact_mod_cast h
  rw [hreal]
  congr 2
  funext i
  rw [pivotNormalFrameBasis_apply]
  rfl

/-- A global finite sum of fixed-pivot Gram determinants.  The pivot cells
are a disjoint finite Borel partition, so exactly one summand is live at each
point.  This is a total scalar representative, rather than a matrix whose
index type changes with the point. -/
def gluedPivotNormalGramSq {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) : ℝ :=
  ∑ I : Finset (Fin m), Set.indicator (normalPivotCell f I)
    (fun y => (pivotDerivativeGram f I y).det) x

/-- The glued fixed-pivot Gram square is Borel under the literal C²
hypothesis. -/
theorem measurable_gluedPivotNormalGramSq {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f) :
    Measurable (gluedPivotNormalGramSq f) := by
  classical
  unfold gluedPivotNormalGramSq
  apply Finset.measurable_sum
  intro I _
  exact (measurable_pivotDerivativeGram_det f hf I).indicator
    (measurableSet_normalPivotCell f (hf.of_le (by norm_num)) I)

/-- The finite glued scalar is exactly the square of the intrinsic normal
Gram factor.  The proof uses the unique active pivot set at the point and the
cellwise orthonormal-basis calculation above. -/
theorem gluedPivotNormalGramSq_eq_normalGram_sq {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (x : NSRSAmbient d) :
    gluedPivotNormalGramSq f x =
      (normalGramFactor (rankSelectedNormalRestriction f x)) ^ 2 := by
  classical
  let I : Finset (Fin m) := activeNormalPivotSet f x
  have hx : x ∈ normalPivotCell f I := rfl
  have hnot : ∀ J : Finset (Fin m), J ≠ I → x ∉ normalPivotCell f J := by
    intro J hJI hxJ
    apply hJI
    exact hxJ.symm.trans hx
  unfold gluedPivotNormalGramSq
  rw [Finset.sum_eq_single I]
  · rw [Set.indicator_of_mem hx]
    rw [normalGramFactor_rankSelectedNormalRestriction_eq]
    exact (normalGram_sq_eq_pivotDerivativeGram_det_on_cell f I x hx).symm
  · intro J _ hJI
    exact Set.indicator_of_notMem (hnot J hJI) _
  · simp

/-- The intrinsic NSR-S normal Gram itself is Borel: it is the nonnegative
square root of the finite-pivot determinant representative.  This closes the
previously missing measurability route for the live G_q denominator. -/
theorem measurable_normalGramFactor_rankSelectedNormalRestriction {d m : ℕ}
    (f : NSRSAmbient d → NSRSAmbient m) (hf : ContDiff ℝ 2 f) :
    Measurable (fun x => normalGramFactor (rankSelectedNormalRestriction f x)) := by
  have hrepr : (fun x => normalGramFactor (rankSelectedNormalRestriction f x)) =
      fun x => √(gluedPivotNormalGramSq f x) := by
    funext x
    rw [gluedPivotNormalGramSq_eq_normalGram_sq]
    simpa [abs_of_nonneg (normalGramFactor_nonneg (rankSelectedNormalRestriction f x))]
      using (Real.sqrt_sq_eq_abs (normalGramFactor (rankSelectedNormalRestriction f x))).symm
  rw [hrepr]
  exact (measurable_gluedPivotNormalGramSq f hf).sqrt

end

end VPSP.P2NSRSPivotNormalScale

#print axioms VPSP.P2NSRSPivotNormalScale.measurable_pivotDerivativeGramEntry
#print axioms VPSP.P2NSRSPivotNormalScale.normalGram_sq_eq_pivotDerivativeGram_det_on_cell
#print axioms VPSP.P2NSRSPivotNormalScale.measurable_gluedPivotNormalGramSq
#print axioms VPSP.P2NSRSPivotNormalScale.gluedPivotNormalGramSq_eq_normalGram_sq
#print axioms VPSP.P2NSRSPivotNormalScale.measurable_normalGramFactor_rankSelectedNormalRestriction
