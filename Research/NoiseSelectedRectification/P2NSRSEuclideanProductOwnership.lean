import Research.NoiseSelectedRectification.P2NSRSInverseProductOwnership
import Research.NoiseSelectedRectification.P2NSRSEuclideanProductCoordinate

/-!
# Literal-stratum ownership in Euclidean product coordinates

This transports the existing NSR-S owned inverse-product region into the
explicit `WithLp 2` target.  The transport preserves the same source chart,
target validity and literal stratum criterion; it is not a new atlas.
-/

namespace VPSP.P2NSRSEuclideanProductOwnership

open Filter Set Topology
open VPSP.P1CleanStratumLocalGeometry
open VPSP.P1ProjectedDerivativeRankChart
open VPSP.P1RankSelectedInverseTubeDifferential
open VPSP.P2NSRSCleanStratumCompatibility
open VPSP.P2NSRSFibreSkeleton
open VPSP.P2NSRSInverseProductOwnership
open VPSP.P2NSRSEuclideanProductCoordinate
open VPSP.P2NSRSStratumOwnership

noncomputable section

/-- A literal NSR-S stratum has a chart-valid owned product region in the
Euclidean product coordinate.  Its target set is exactly the `WithLp 2`
image of the old max-norm product region; no equality of the two metrics is
assumed. -/
theorem exists_owned_euclideanProductRegion
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ r : ℝ, 0 < r ∧
      let rawRegion :=
        Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 r ×ˢ
        Metric.ball (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 r
      let euclideanRegion := WithLp.toLp 2 '' rawRegion
      euclideanRegion ⊆
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈ euclideanRegion,
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x) := by
  rcases exists_owned_inverseProductBall data hclean howner alpha hx with
    ⟨r, hr, htarget, hstratum⟩
  refine ⟨r, hr, ?_, ?_⟩
  · rintro q ⟨p, hp, rfl⟩
    rw [mem_euclideanRankSelectedProductChart_target_iff]
    simpa using htarget hp
  · rintro q ⟨p, hp, rfl⟩
    rw [euclideanRankSelectedProductChart_symm_apply]
    simpa using hstratum p hp

/-- The Euclidean transport of the canonical closed inverse-product subcell is
compact, Borel, chart-valid and still literally stratum-owned.  The
Lipschitz constant is retained because `WithLp.ofLp` is 1-Lipschitz from the
Euclidean product to the raw max-norm product. -/
theorem exists_compact_lipschitz_owned_euclideanProductSubcell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)] :
    ∃ K : NNReal, ∃ rho : ℝ, 0 < rho ∧
      let rawRegion :=
        Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
        Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
          (hclean.1.of_le (by norm_num)) x x).2 rho
      let euclideanRegion := WithLp.toLp 2 '' rawRegion
      euclideanRegion ⊆
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).target ∧
      IsCompact euclideanRegion ∧ MeasurableSet euclideanRegion ∧
      LipschitzOnWith K
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm euclideanRegion ∧
      ∀ q ∈ euclideanRegion,
        (euclideanRankSelectedProductChart data.forward
          (hclean.1.of_le (by norm_num)) x).symm q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x) := by
  rcases exists_compact_lipschitz_owned_inverseProductSubcell
      data hclean howner alpha hx with
    ⟨K, rho, hrho, htarget, hcompact, hmeas, hlip, hstratum⟩
  let rawRegion :=
    Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).1 rho ×ˢ
    Metric.closedBall (rankSelectedOrthogonalProductChart data.forward
      (hclean.1.of_le (by norm_num)) x x).2 rho
  let euclideanRegion := WithLp.toLp 2 '' rawRegion
  have hcompact_euclidean : IsCompact euclideanRegion := by
    exact hcompact.image
      (WithLp.prod_continuous_toLp 2
        ((fderiv ℝ data.forward x).toLinearMap.range)
        ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker))
  have hmeas_euclidean : MeasurableSet euclideanRegion :=
    hcompact_euclidean.isClosed.measurableSet
  refine ⟨K, rho, hrho, ?_, hcompact_euclidean, hmeas_euclidean, ?_, ?_⟩
  · rintro q ⟨p, hp, rfl⟩
    rw [mem_euclideanRankSelectedProductChart_target_iff]
    simpa [rawRegion] using htarget hp
  · have hmaps : Set.MapsTo WithLp.ofLp euclideanRegion rawRegion := by
      rintro q ⟨p, hp, rfl⟩
      simpa [euclideanRegion] using hp
    have hoflp : LipschitzOnWith 1 WithLp.ofLp euclideanRegion := by
      exact (WithLp.prod_lipschitzWith_ofLp 2 _ _).lipschitzOnWith
    have hcomp := hlip.comp hoflp hmaps
    change LipschitzOnWith K
      (fun q => (rankSelectedOrthogonalProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).symm (WithLp.ofLp q)) euclideanRegion
    simpa [mul_one, Function.comp_def] using hcomp
  · rintro q ⟨p, hp, rfl⟩
    rw [euclideanRankSelectedProductChart_symm_apply]
    simpa [rawRegion] using hstratum p hp

/-- The metric-coherent strict Euclidean local inverse admits one positive
ball on which it agrees with the existing owned inverse chart.  The same ball
is chart-valid and recognizes the literal stratum by its zero residual
coordinate.  This is the local physical-domain bridge required before an L2
normal Jacobian can enter a compact COV argument; it uses no new atlas or
normal frame. -/
theorem exists_owned_euclideanLocalInverseBall
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let U := Metric.ball q0 r
      U ⊆ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈ U,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q =
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let rawChart := rankSelectedOrthogonalProductChart data.forward hf x
  let euclideanChart := euclideanRankSelectedProductChart data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  rcases exists_owned_euclideanProductRegion data hclean howner alpha hx with
    ⟨rraw, hrraw, htargetRaw, hstratumRaw⟩
  have hagree : {q |
      euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
        euclideanChart.symm q} ∈ 𝓝 q0 := by
    exact eventuallyEq_euclideanLocalInverse_euclideanChart_symm data.forward hf x
  rcases Metric.mem_nhds_iff.mp hagree with ⟨ragree, hragree, hagreeBall⟩
  let r := min rraw ragree
  have hr : 0 < r := lt_min hrraw hragree
  have hq0 : q0 = WithLp.toLp 2 (rawChart x) := by
    change WithLp.toLp 2 (rankSelectedProductCoordinate data.forward hf x x) = _
    rw [rankSelectedProductCoordinate_eq_chart]
  refine ⟨r, hr, ?_, ?_⟩
  · intro q hq
    let rawRegion :=
      Metric.ball (rawChart x).1 rraw ×ˢ Metric.ball (rawChart x).2 rraw
    let euclideanRegion := WithLp.toLp 2 '' rawRegion
    have hqdist : dist q q0 < r := Metric.mem_ball.mp hq
    have hfst : dist q.fst q0.fst < rraw :=
      (WithLp.dist_fst_le q q0).trans_lt
        (lt_of_lt_of_le hqdist (min_le_left _ _))
    have hsnd : dist q.snd q0.snd < rraw :=
      (WithLp.dist_snd_le q q0).trans_lt
        (lt_of_lt_of_le hqdist (min_le_left _ _))
    have hraw : WithLp.ofLp q ∈ rawRegion := by
      change dist q.fst (rawChart x).1 < rraw ∧ dist q.snd (rawChart x).2 < rraw
      rw [hq0] at hfst hsnd
      exact ⟨hfst, hsnd⟩
    have hqregion : q ∈ euclideanRegion := by
      exact ⟨WithLp.ofLp q, hraw, WithLp.toLp_ofLp 2 q⟩
    change euclideanRegion ⊆ euclideanChart.target at htargetRaw
    exact htargetRaw hqregion
  · intro q hq
    have hqdist : dist q q0 < r := Metric.mem_ball.mp hq
    have hqagree :
        euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
          euclideanChart.symm q :=
      hagreeBall (Metric.mem_ball.mpr
        (lt_of_lt_of_le hqdist (min_le_right _ _)))
    refine ⟨hqagree, ?_⟩
    let rawRegion :=
      Metric.ball (rawChart x).1 rraw ×ˢ Metric.ball (rawChart x).2 rraw
    let euclideanRegion := WithLp.toLp 2 '' rawRegion
    have hfst : dist q.fst q0.fst < rraw :=
      (WithLp.dist_fst_le q q0).trans_lt
        (lt_of_lt_of_le hqdist (min_le_left _ _))
    have hsnd : dist q.snd q0.snd < rraw :=
      (WithLp.dist_snd_le q q0).trans_lt
        (lt_of_lt_of_le hqdist (min_le_left _ _))
    have hraw : WithLp.ofLp q ∈ rawRegion := by
      change dist q.fst (rawChart x).1 < rraw ∧ dist q.snd (rawChart x).2 < rraw
      rw [hq0] at hfst hsnd
      exact ⟨hfst, hsnd⟩
    have hqregion : q ∈ euclideanRegion :=
      ⟨WithLp.ofLp q, hraw, WithLp.toLp_ofLp 2 q⟩
    change ∀ q ∈ euclideanRegion,
      euclideanChart.symm q ∈ data.stratum alpha ↔
        q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
          (data.forward x) at hstratumRaw
    rw [hqagree]
    exact hstratumRaw q hqregion

/-- A half-radius closure of the owned Euclidean inverse-germ ball is compact
and Borel while retaining chart validity, inverse agreement, and the literal
stratum criterion. This gives one actual compact physical COV domain in the
same L2 metric as the normal Gaussian calculation. No Lipschitz or COV
conclusion is smuggled in here; those remain separate analytic nodes. -/
theorem exists_compact_borel_owned_euclideanLocalInverseCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha) :
    ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let C := Metric.closedBall q0 r
      IsCompact C ∧ MeasurableSet C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈ C,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q =
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x)) := by
  rcases exists_owned_euclideanLocalInverseBall data hclean howner alpha hx with
    ⟨r0, hr0, htarget, hagree⟩
  let r := r0 / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < r0 := by dsimp [r]; linarith
  refine ⟨r, hr, ?_, Metric.isClosed_closedBall.measurableSet, ?_, ?_⟩
  · exact isCompact_closedBall _ _
  · intro q hq
    exact htarget (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hq).trans_lt hr_lt))
  · intro q hq
    exact hagree q (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hq).trans_lt hr_lt))

/-- The compact Euclidean inverse-germ cell can be chosen inside the already
derived inverse-Lipschitz chart subcell. Hence the same physical cell carries
literal ownership, L2 inverse-germ agreement, and a genuine Lipschitz bound
for the metric-coherent inverse. This is a local COV-domain package only: no
change-of-variables or Hausdorff density conclusion is made here. -/
theorem exists_compact_borel_lipschitz_owned_euclideanLocalInverseCell
    {d m : ℕ} {ι : Type*} [Countable ι]
    (data : NSRSFibreSkeleton d m ι)
    (hclean : HasCleanStratumCompatibility data)
    (howner : HasLocalStratumOwnership data)
    (alpha : ι) {x : NSRSAmbient d} (hx : x ∈ data.stratum alpha)
    [MeasurableSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [BorelSpace ((fderiv ℝ data.forward x).toLinearMap.range)]
    [MeasurableSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)]
    [BorelSpace ((fderiv ℝ (derivativeRangeResidual data.forward x) x).toLinearMap.ker)] :
    ∃ K : NNReal, ∃ r : ℝ, 0 < r ∧
      let q0 := euclideanRankSelectedProductCoordinate data.forward
        (hclean.1.of_le (by norm_num)) x x
      let C := Metric.closedBall q0 r
      IsCompact C ∧ MeasurableSet C ∧
      LipschitzOnWith K
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x) C ∧
      C ⊆ (euclideanRankSelectedProductChart data.forward
        (hclean.1.of_le (by norm_num)) x).target ∧
      ∀ q ∈ C,
        euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q =
          (euclideanRankSelectedProductChart data.forward
            (hclean.1.of_le (by norm_num)) x).symm q ∧
        (euclideanRankSelectedProductCoordinateLocalInverse data.forward
          (hclean.1.of_le (by norm_num)) x q ∈ data.stratum alpha ↔
          q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
            (data.forward x)) := by
  let hf : ContDiff ℝ 1 data.forward := hclean.1.of_le (by norm_num)
  let rawChart := rankSelectedOrthogonalProductChart data.forward hf x
  let euclideanChart := euclideanRankSelectedProductChart data.forward hf x
  let q0 := euclideanRankSelectedProductCoordinate data.forward hf x x
  rcases exists_compact_lipschitz_owned_euclideanProductSubcell
      data hclean howner alpha hx with
    ⟨K, rho, hrho, htargetRaw, _hcompactRaw, _hmeasRaw, hlipRaw, hstratumRaw⟩
  have hagree : {q |
      euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
        euclideanChart.symm q} ∈ 𝓝 q0 := by
    exact eventuallyEq_euclideanLocalInverse_euclideanChart_symm data.forward hf x
  rcases Metric.mem_nhds_iff.mp hagree with ⟨ragree, hragree, hagreeBall⟩
  let r := min (rho / 2) (ragree / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hr_le_rho : r ≤ rho := (min_le_left _ _).trans (by linarith)
  have hr_lt_agree : r < ragree := (min_le_right _ _).trans_lt (by linarith)
  have hq0 : q0 = WithLp.toLp 2 (rawChart x) := by
    change WithLp.toLp 2 (rankSelectedProductCoordinate data.forward hf x x) = _
    rw [rankSelectedProductCoordinate_eq_chart]
  let rawRegion :=
    Metric.closedBall (rawChart x).1 rho ×ˢ Metric.closedBall (rawChart x).2 rho
  let euclideanRegion := WithLp.toLp 2 '' rawRegion
  have hmemRegion : ∀ q ∈ Metric.closedBall q0 r, q ∈ euclideanRegion := by
    intro q hq
    have hfst : dist q.fst q0.fst ≤ rho :=
      (WithLp.dist_fst_le q q0).trans
        ((Metric.mem_closedBall.mp hq).trans hr_le_rho)
    have hsnd : dist q.snd q0.snd ≤ rho :=
      (WithLp.dist_snd_le q q0).trans
        ((Metric.mem_closedBall.mp hq).trans hr_le_rho)
    have hraw : WithLp.ofLp q ∈ rawRegion := by
      change dist q.fst (rawChart x).1 ≤ rho ∧ dist q.snd (rawChart x).2 ≤ rho
      rw [hq0] at hfst hsnd
      exact ⟨hfst, hsnd⟩
    exact ⟨WithLp.ofLp q, hraw, WithLp.toLp_ofLp 2 q⟩
  have hagreeCell : ∀ q ∈ Metric.closedBall q0 r,
      euclideanRankSelectedProductCoordinateLocalInverse data.forward hf x q =
        euclideanChart.symm q := by
    intro q hq
    exact hagreeBall (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hq).trans_lt hr_lt_agree))
  refine ⟨K, r, hr, isCompact_closedBall _ _, Metric.isClosed_closedBall.measurableSet, ?_, ?_, ?_⟩
  · intro p hp q hq
    have hpRegion := hmemRegion p hp
    have hqRegion := hmemRegion q hq
    have hmetric := hlipRaw hpRegion hqRegion
    rw [hagreeCell p hp, hagreeCell q hq]
    exact hmetric
  · intro q hq
    change euclideanRegion ⊆ euclideanChart.target at htargetRaw
    exact htargetRaw (hmemRegion q hq)
  · intro q hq
    refine ⟨hagreeCell q hq, ?_⟩
    change ∀ q ∈ euclideanRegion,
      euclideanChart.symm q ∈ data.stratum alpha ↔
        q.fst = derivativeRangeProjection (fderiv ℝ data.forward x)
          (data.forward x) at hstratumRaw
    rw [hagreeCell q hq]
    exact hstratumRaw q (hmemRegion q hq)

end

#print axioms VPSP.P2NSRSEuclideanProductOwnership.exists_owned_euclideanProductRegion
#print axioms VPSP.P2NSRSEuclideanProductOwnership.exists_compact_lipschitz_owned_euclideanProductSubcell
#print axioms VPSP.P2NSRSEuclideanProductOwnership.exists_owned_euclideanLocalInverseBall
#print axioms VPSP.P2NSRSEuclideanProductOwnership.exists_compact_borel_owned_euclideanLocalInverseCell
#print axioms VPSP.P2NSRSEuclideanProductOwnership.exists_compact_borel_lipschitz_owned_euclideanLocalInverseCell
