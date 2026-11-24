import Mathlib.Topology.Instances.ENNReal.Lemmas
namespace VPSP.P2ENNRealFiniteLimitDiscovery
open Filter Topology
open scoped ENNReal
noncomputable section

theorem tendsto_inv_ofReal_affine_at_zero :
    Tendsto (fun δ : ℝ => (ENNReal.ofReal (1 - δ))⁻¹) (𝓝 0) (𝓝 1) := by
  simpa using (tendsto_inv_iff.mpr ((ENNReal.continuous_ofReal.tendsto 1).comp
    ((show Tendsto (fun δ : ℝ => 1 - δ) (𝓝 0) (𝓝 1) from by
      convert ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).sub continuousAt_id).tendsto using 1 <;> (try norm_num) <;> (try (funext δ; simp [Pi.sub_apply, Pi.add_apply]))))))

theorem tendsto_ofReal_affine_at_zero :
    Tendsto (fun δ : ℝ => ENNReal.ofReal (1 + δ)) (𝓝 0) (𝓝 1) := by
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp
    ((show Tendsto (fun δ : ℝ => 1 + δ) (𝓝 0) (𝓝 1) from by
      convert ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).add continuousAt_id).tendsto using 1 <;> (try norm_num) <;> (try (funext δ; simp [Pi.sub_apply, Pi.add_apply]))))

end
end VPSP.P2ENNRealFiniteLimitDiscovery
#print axioms VPSP.P2ENNRealFiniteLimitDiscovery.tendsto_inv_ofReal_affine_at_zero
