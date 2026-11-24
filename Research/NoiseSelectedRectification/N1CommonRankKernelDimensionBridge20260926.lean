import Mathlib

/-!
# N1 common-rank to kernel-dimension bridge

A variable-slice Hausdorff assembly may use different codomains for two
finite-dimensional derivative maps, but its source tangent space is fixed.
The rank-nullity identity therefore transports a common range rank into a
common kernel (fibre) dimension.  This is an algebraic bridge only: it does
not identify the kernels, their images, or any physical Hausdorff measure.
-/

namespace VPSP.N1CommonRankKernelDimensionBridge20260926

noncomputable section

/-- Common finite-dimensional range rank on a fixed source forces common
kernel dimension, even when the two maps have different codomains. -/
theorem finrank_ker_eq_of_finrank_range_eq
    {𝕜 E F G : Type*}
    [Field 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [FiniteDimensional 𝕜 F]
    [AddCommGroup G] [Module 𝕜 G] [FiniteDimensional 𝕜 G]
    (A : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G)
    (hrank : Module.finrank 𝕜 A.range = Module.finrank 𝕜 B.range) :
    Module.finrank 𝕜 A.ker = Module.finrank 𝕜 B.ker := by
  have hA := A.finrank_range_add_finrank_ker
  have hB := B.finrank_range_add_finrank_ker
  omega

/-- Contrapositive form: different kernel dimensions force different range
ranks for maps with a common finite-dimensional source. -/
theorem finrank_range_ne_of_finrank_ker_ne
    {𝕜 E F G : Type*}
    [Field 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [FiniteDimensional 𝕜 F]
    [AddCommGroup G] [Module 𝕜 G] [FiniteDimensional 𝕜 G]
    (A : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G)
    (hker : Module.finrank 𝕜 A.ker ≠ Module.finrank 𝕜 B.ker) :
    Module.finrank 𝕜 A.range ≠ Module.finrank 𝕜 B.range := by
  intro hrank
  exact hker (finrank_ker_eq_of_finrank_range_eq A B hrank)

end
end VPSP.N1CommonRankKernelDimensionBridge20260926

#print axioms VPSP.N1CommonRankKernelDimensionBridge20260926.finrank_ker_eq_of_finrank_range_eq
#print axioms VPSP.N1CommonRankKernelDimensionBridge20260926.finrank_range_ne_of_finrank_ker_ne
