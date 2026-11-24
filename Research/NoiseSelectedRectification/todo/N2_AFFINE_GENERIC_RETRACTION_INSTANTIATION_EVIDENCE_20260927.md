# Affine canonical selected cells in the generic common frame

`N2AffineGenericRetractionInstantiation20260927.lean` instantiates the generic rank-one selected-tail theorem on the original affine canonical disk allocation. `affine_selected_source_retraction` keeps the zero-line projection inside the same selected source and identifies its displacement with `|p.1|`. `affine_standardGaussian_tangent_tight` and the existing Gaussian normal small-ball theorem discharge the two measure inputs. `affine_actual_prior_frame_and_selected_tail` couples the resulting tail estimate with exact transport of the actual Gaussian prior and full finite-noise likelihood measure to the physical normal × tangent frame.

The selected-tail conclusion assumes `HasCanonicalNearLevelNonescape` for the original affine skeleton and nonemptiness of its zero fibre. Those premises are displayed in the theorem. This file does not produce canonical nonescape or a generic nonlinear NSR-S source retraction.

Focused Lean compilation passed. The four `#print axioms` checks list only `propext`, `Classical.choice`, and `Quot.sound`.
