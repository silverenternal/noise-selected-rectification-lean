import Mathlib

namespace VPSP.P2RestrictedSmallNoiseLimitMiddleware

open Filter Topology

/-!
This file records the exact analytic middleware needed when a certified tangent
cell is obtained by restricting a full physical rectangle.  The geometric
identification of the remainder is deliberately left to the caller; once its
rescaled contribution is shown to vanish, the restricted limit follows by
subtraction.  Thus this theorem does not silently identify an arbitrary
allocation cell with a rectangle.
-/

theorem tendsto_sub_of_tendsto_and_tendsto
    {α β : Type*} [TopologicalSpace α] [AddGroup β] [TopologicalSpace β]
    [ContinuousSub β] {l₁ : Filter α} {f g : α → β} {a b : β}
    (hf : Tendsto f l₁ (𝓝 a)) (hg : Tendsto g l₁ (𝓝 b)) :
    Tendsto (fun n => f n - g n) l₁ (𝓝 (a - b)) := by
  simpa only [Pi.sub_apply] using hf.sub hg

theorem tendsto_restricted_integral_of_full_and_remainder
    {α : Type*} [TopologicalSpace α] [Preorder α]
    {full rem : α → ℝ} {fullLimit : ℝ}
    (hfull : Tendsto full atTop (𝓝 fullLimit))
    (hrem : Tendsto rem atTop (𝓝 0)) :
    Tendsto (fun n => full n - rem n) atTop (𝓝 fullLimit) := by
  have hsub := tendsto_sub_of_tendsto_and_tendsto hfull hrem
  simpa using hsub

end VPSP.P2RestrictedSmallNoiseLimitMiddleware

#print axioms VPSP.P2RestrictedSmallNoiseLimitMiddleware.tendsto_sub_of_tendsto_and_tendsto
#print axioms VPSP.P2RestrictedSmallNoiseLimitMiddleware.tendsto_restricted_integral_of_full_and_remainder
