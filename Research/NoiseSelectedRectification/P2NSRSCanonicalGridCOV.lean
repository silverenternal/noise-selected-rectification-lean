import Research.NoiseSelectedRectification.P2NSRSCanonicalCellCover

/-!
# Reciprocal-grid canonical local COV certificates

The original canonical local COV radius is a `Classical.choose` witness.  It
is valid pointwise, but an arbitrary positive choice is unsuitable for any
future uniform positive-witness estimate.  This module derives a countable
reciprocal-grid replacement.  It does not claim Borelness of the resulting
index layers; that requires a separate closed-layer analysis of the complete
local COV predicate.  It does remove arbitrary real witness selection from
the quantitative radius/lower-Jacobian choice itself.
-/

namespace VPSP.P2NSRSCanonicalGridCOV

open Filter Set Topology
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSCanonicalCellCover
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSLocalCOVCell
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- A valid local COV certificate remains valid after simultaneously reducing
the physical radius and the certified Jacobian lower bound. -/
theorem isCanonicalOwnedCOVCell_mono
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) {r c r' c' : ℝ}
    (h : IsCanonicalOwnedCOVCell data hclean alpha x r c)
    (hr' : 0 < r') (hrle : r' ≤ r) (hc' : 0 < c') (hcle : c' ≤ c) :
    IsCanonicalOwnedCOVCell data hclean alpha x r' c' := by
  rcases h with ⟨hr, hc, hsource, _hmeas, hinj, hchart, hderiv, hdet, hosc, hslice, htarget⟩
  have hsub : localCOVCellSource (x : NSRSAmbient d) r' ⊆
      localCOVCellSource (x : NSRSAmbient d) r := by
    exact Metric.ball_subset_ball hrle
  refine ⟨hr', hc', hsub.trans hsource, localCOVCellSource_measurable _ _, hinj.mono hsub,
    hchart, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hderiv z (hsub hz)).mono hsub
  · intro z hz
    exact hcle.trans (hdet z (hsub hz))
  · intro z hz
    exact hosc z (hsub hz)
  · intro z hz
    exact hslice z (hsub hz)
  · intro z hz
    exact htarget z (hsub hz)

/-- A local COV certificate with both quantitative coordinates selected from
the same reciprocal natural-number grid. -/
def IsReciprocalGridCanonicalOwnedCOVCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (alpha : ι) (x : data.stratum alpha) (n : ℕ) : Prop :=
  IsCanonicalOwnedCOVCell data hclean alpha x
    (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))

/-- Every pointwise local COV certificate admits a reciprocal-grid
refinement.  This is where positivity is converted to a countable witness,
not assumed as an additional radius or conditioning field. -/
theorem exists_reciprocalGridCanonicalOwnedCOVCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha) :
    ∃ n, IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n := by
  rcases exists_canonicalOwnedCOVCell data hclean howner alpha x with ⟨r, c, hcert⟩
  rcases exists_nat_one_div_lt hcert.1 with ⟨nr, hnr⟩
  rcases exists_nat_one_div_lt hcert.2.1 with ⟨nc, hnc⟩
  let n := max nr nc
  have hnrle : nr ≤ n := Nat.le_max_left _ _
  have hncle : nc ≤ n := Nat.le_max_right _ _
  have hnrden : (nr : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hnrle
  have hncden : (nc : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ hncle
  have hgrid_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hgrid_r : 1 / ((n : ℝ) + 1) ≤ r := by
    calc
      1 / ((n : ℝ) + 1) ≤ 1 / ((nr : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hnrden
      _ ≤ r := hnr.le
  have hgrid_c : 1 / ((n : ℝ) + 1) ≤ c := by
    calc
      1 / ((n : ℝ) + 1) ≤ 1 / ((nc : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hncden
      _ ≤ c := hnc.le
  exact ⟨n, isCanonicalOwnedCOVCell_mono data hclean alpha x hcert
    hgrid_pos hgrid_r hgrid_pos hgrid_c⟩

/-- The least valid reciprocal-grid local COV index. -/
noncomputable def reciprocalGridCanonicalOwnedCOVCellIndex
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha) : ℕ :=
  by
    classical
    exact Nat.find (exists_reciprocalGridCanonicalOwnedCOVCell data hclean howner alpha x)

theorem reciprocalGridCanonicalOwnedCOVCellIndex_spec
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha) :
    IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x
      (reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x) :=
  by
    classical
    exact Nat.find_spec (exists_reciprocalGridCanonicalOwnedCOVCell data hclean howner alpha x)

/-- Any explicit grid certificate bounds the canonical least index from
above.  This is the required bridge from a future uniform periodic local-COV
estimate to a uniform lower radius and Jacobian bound. -/
theorem reciprocalGridCanonicalOwnedCOVCellIndex_le_of_certificate
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha)
    (n : ℕ) (hn : IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x n) :
    reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x ≤ n := by
  classical
  exact Nat.find_min' (exists_reciprocalGridCanonicalOwnedCOVCell data hclean howner alpha x) hn

/-- The selected reciprocal-grid radius is strictly positive. -/
theorem reciprocalGridCanonicalOwnedCOVCellRadius_pos
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha) :
    0 < 1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x : ℝ) + 1) := by
  positivity

/-- The actual source ball associated to the least reciprocal-grid
certificate.  This is a usable physical source, not merely a natural-number
existence proof. -/
def reciprocalGridCanonicalOwnedCOVCellSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha) :
    Set (NSRSAmbient d) :=
  localCOVCellSource (x : NSRSAmbient d)
    (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x : ℝ) + 1))

theorem reciprocalGridCanonicalOwnedCOVCell_spec
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha) :
    IsCanonicalOwnedCOVCell data hclean alpha x
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x : ℝ) + 1))
      (1 / ((reciprocalGridCanonicalOwnedCOVCellIndex data hclean howner alpha x : ℝ) + 1)) :=
  reciprocalGridCanonicalOwnedCOVCellIndex_spec data hclean howner alpha x

theorem mem_reciprocalGridCanonicalOwnedCOVCellSource
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha) :
    (x : NSRSAmbient d) ∈
      reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha x := by
  unfold reciprocalGridCanonicalOwnedCOVCellSource localCOVCellSource
  exact Metric.mem_ball_self
    (reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner alpha x).1

/-- Reciprocal-grid sources are literal metric balls, hence open.  This is the
topological fact consumed by the one global physical allocation; it avoids
recovering openness from an opaque chosen radius. -/
theorem reciprocalGridCanonicalOwnedCOVCellSource_isOpen
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha) :
    IsOpen (reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha x) := by
  unfold reciprocalGridCanonicalOwnedCOVCellSource localCOVCellSource
  exact Metric.isOpen_ball

/-- The reciprocal-grid source retains the literal target-fibre ownership
property of the original local COV cell. -/
theorem reciprocalGridCanonicalOwnedCOVCellSource_recognizes_stratum
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι) (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data) (alpha : ι) (x : data.stratum alpha)
    {z : NSRSAmbient d}
    (hz : z ∈ reciprocalGridCanonicalOwnedCOVCellSource data hclean howner alpha x) :
    data.forward z = data.target ↔ z ∈ data.stratum alpha :=
  (reciprocalGridCanonicalOwnedCOVCell_spec data hclean howner alpha x).2.2.2.2.2.2.2.2.2.2 z hz

end

end VPSP.P2NSRSCanonicalGridCOV

#print axioms VPSP.P2NSRSCanonicalGridCOV.isCanonicalOwnedCOVCell_mono
#print axioms VPSP.P2NSRSCanonicalGridCOV.exists_reciprocalGridCanonicalOwnedCOVCell
#print axioms VPSP.P2NSRSCanonicalGridCOV.reciprocalGridCanonicalOwnedCOVCellIndex_spec
#print axioms VPSP.P2NSRSCanonicalGridCOV.reciprocalGridCanonicalOwnedCOVCellSource_recognizes_stratum
