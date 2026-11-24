import Research.NoiseSelectedRectification.N2PeriodicExplicitIsolatedInverseDensity20260927
import Research.NoiseSelectedRectification.N2PeriodicOriginalSelectedMixedChargeBridge20260927

/-! The explicit upper-strip image density transports physical likelihood.
It cannot by itself transport the Gaussian factor of the canonical intrinsic
root `G_q` through a fixed tangential displacement with a uniform constant.
The witness below lies inside the common radius-`1/2` root chart, although
membership in a particular disjointified original owner cell is not claimed. -/

namespace VPSP.N2PeriodicExplicitIsolatedGqTransferObstruction20260927

open Set
open VPSP.P1PeriodicMixedCodimensionWitness
open VPSP.N2PeriodicExplicitIsolatedCOV20260927
open VPSP.N2PeriodicExplicitIsolatedInverseDensity20260927

noncomputable section

/-- A fixed tangential displacement of `1/4`, strictly inside the root
chart's radius `1/2`, defeats every root-to-source Gaussian bound. -/
theorem no_uniform_root_gaussian_transfer_at_quarter
    (C x : ℝ) (hx : 4 * (C + 1) ≤ x) :
    C * Real.exp (-((x + 1 / 4) ^ 2) / 2) <
      Real.exp (-(x ^ 2) / 2) := by
  have hbase : 0 < Real.exp (-((x + 1 / 4) ^ 2) / 2) := Real.exp_pos _
  have hexp : C < Real.exp (x / 4 + 1 / 32) := by
    have h := Real.add_one_le_exp (x / 4 + 1 / 32)
    linarith
  have hmul := mul_lt_mul_of_pos_left hexp hbase
  rw [← Real.exp_add] at hmul
  have hpow : -((x + 1 / 4) ^ 2) / 2 + (x / 4 + 1 / 32) =
      -(x ^ 2) / 2 := by ring
  rw [hpow] at hmul
  simpa only [mul_comm] using hmul

/-- The obstruction already occurs along the integer family of actual
isolated-root centres. The test point is in the explicit source strip and
its image has inverse Jacobian one. -/
theorem integer_root_chart_gaussian_transfer_obstruction
    (C : ℝ) :
    ∃ n : ℕ,
      let root : ℝ × ℝ := ((n : ℝ), 1)
      let source : ℝ × ℝ := ((n : ℝ) + 1 / 4, 1)
      root = periodicIsolatedPoint (n : ℤ) ∧
      source ∈ isolatedCOVSource ∧
      dist source root = 1 / 4 ∧
      isolatedCOVChart source ∈ isolatedCOVImage ∧
      isolatedCOVInverseJacobian (isolatedCOVChart source) = 1 ∧
      C * Real.exp (-(source.1 ^ 2) / 2) <
        Real.exp (-(root.1 ^ 2) / 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (C + 1))
  refine ⟨n, ?_⟩
  dsimp
  have hsource : ((n : ℝ) + 1 / 4, (1 : ℝ)) ∈ isolatedCOVSource := by
    norm_num [isolatedCOVSource]
  refine ⟨by simp [periodicIsolatedPoint], hsource, ?_,
    isolatedCOVChart_mem_image hsource, ?_, ?_⟩
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · norm_num [isolatedCOVInverseJacobian, isolatedCOVChart]
  · exact no_uniform_root_gaussian_transfer_at_quarter C n hn.le

end
end VPSP.N2PeriodicExplicitIsolatedGqTransferObstruction20260927

#print axioms VPSP.N2PeriodicExplicitIsolatedGqTransferObstruction20260927.no_uniform_root_gaussian_transfer_at_quarter
#print axioms VPSP.N2PeriodicExplicitIsolatedGqTransferObstruction20260927.integer_root_chart_gaussian_transfer_obstruction
