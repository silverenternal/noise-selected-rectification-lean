import Research.NoiseSelectedRectification.P2NSRSCanonicalGridCOV

/-!
# Boundary for Borel full local-COV certificate layers

The reciprocal-grid construction removes the arbitrary real radius and
Jacobian choices from a local COV certificate.  What it does not establish is
the descriptive-set-theoretic fact that the resulting full certificate
relation is Borel as its centre varies.  This module states that missing fact
at exactly the type used by `Nat.find`, and proves all selector consequences
from it.

The condition is deliberately an input here.  The current local COV theorem
is pointwise: its source-inclusion, injectivity, derivative, determinant
oscillation, and literal-stratum-recognition clauses all use a chart whose
base point is the varying centre.  Existing continuity results control a
chart with a fixed base point, but do not provide joint Borelness of this
full centre--point relation.
-/

namespace VPSP.P2NSRSFullCOVCertificateLayerBoundary

open MeasureTheory Set
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSStratumOwnership
open VPSP.P2NSRSCanonicalGridCOV

noncomputable section

variable {d m : ℕ} {ι : Type*} [Countable ι]

/-- The exact missing N2 descriptive condition: every fixed reciprocal-grid
full local-COV certificate layer is Borel on its literal stratum subtype. -/
def HasBorelReciprocalGridCanonicalOwnedCOVCellLayers
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) : Prop :=
  ∀ n, MeasurableSet {x : data.stratum alpha |
    IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n}

/-- A concrete, strictly stronger discharge target for the missing moving-chart
regularity theorem.  A proof from joint continuity must establish closedness
of the *whole* certificate relation, including the locally owned literal
stratum clauses; pointwise availability of certificates does not imply this. -/
def HasClosedReciprocalGridCanonicalOwnedCOVCellLayers
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι) : Prop :=
  ∀ n, IsClosed {x : data.stratum alpha |
    IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n}

/-- Closed full moving-centre certificate layers are Borel.  This is the
non-circular entry point for a future joint-continuity or closed-graph proof:
it concerns the literal full relation used by the selector, rather than its
pointwise existence theorem. -/
theorem hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_closed_layers
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data) (alpha : ι)
    (hlayers : HasClosedReciprocalGridCanonicalOwnedCOVCellLayers data hclean alpha) :
    HasBorelReciprocalGridCanonicalOwnedCOVCellLayers data hclean alpha := by
  intro n
  exact (hlayers n).measurableSet

/-- Once the full fixed-index layers are Borel, the existing reciprocal-grid
first-hit selector is Borel.  This is the strongest selector conclusion that
follows without a new joint-continuity theorem for the moving chart. -/
theorem measurable_reciprocalGridCanonicalOwnedCOVCellIndex_of_borel_layers
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι)
    (hlayers : HasBorelReciprocalGridCanonicalOwnedCOVCellLayers data hclean alpha) :
    Measurable (reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha) := by
  classical
  change Measurable (fun x => Nat.find
    (exists_reciprocalGridCanonicalOwnedCOVCell data hclean howner alpha x))
  exact measurable_find
    (p := fun x n => IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n)
    (exists_reciprocalGridCanonicalOwnedCOVCell data hclean howner alpha) hlayers

/-- The selected reciprocal radius becomes Borel under exactly the same
fixed-layer condition. -/
theorem measurable_reciprocalGridCanonicalOwnedCOVCellRadius_of_borel_layers
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι)
    (hlayers : HasBorelReciprocalGridCanonicalOwnedCOVCellLayers data hclean alpha) :
    Measurable (fun x : data.stratum alpha =>
      1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x : ℝ) + 1)) := by
  let radiusOfIndex : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  exact (measurable_of_countable radiusOfIndex).comp
    (measurable_reciprocalGridCanonicalOwnedCOVCellIndex_of_borel_layers
      data hclean howner alpha hlayers)

end

end VPSP.P2NSRSFullCOVCertificateLayerBoundary

#print axioms VPSP.P2NSRSFullCOVCertificateLayerBoundary.measurable_reciprocalGridCanonicalOwnedCOVCellIndex_of_borel_layers
#print axioms VPSP.P2NSRSFullCOVCertificateLayerBoundary.measurable_reciprocalGridCanonicalOwnedCOVCellRadius_of_borel_layers
#print axioms VPSP.P2NSRSFullCOVCertificateLayerBoundary.hasBorelReciprocalGridCanonicalOwnedCOVCellLayers_of_closed_layers
