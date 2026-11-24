import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Instances.ENNReal.Lemmas
namespace VPSP.P2ENNRealRpowFactorLimit
open Filter Topology
open scoped ENNReal
noncomputable section

theorem tendsto_toNNReal_rpow_one (k : ℕ) :
    Tendsto (fun δ : ℝ => (Real.toNNReal (1 + δ) : ℝ≥0∞) ^ (k : ℝ))
      (𝓝 0) (𝓝 1) := by
  have ha : Continuous (fun δ : ℝ => Real.toNNReal (1 + δ)) :=
    continuous_real_toNNReal.comp (continuous_const.add continuous_id)
  have ha0 : Tendsto (fun δ : ℝ => Real.toNNReal (1 + δ)) (𝓝 0) (𝓝 1) := by
    simpa using ha.tendsto 0
  have hbase : Tendsto (fun δ : ℝ => (Real.toNNReal (1 + δ) : ℝ≥0∞))
      (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using (ENNReal.continuous_coe.tendsto 1).comp ha0
  have hp := (ENNReal.continuous_rpow_const (y := (k : ℝ))).tendsto 1
  simpa [Function.comp_def] using hp.comp hbase

end
end VPSP.P2ENNRealRpowFactorLimit
#print axioms VPSP.P2ENNRealRpowFactorLimit.tendsto_toNNReal_rpow_one
