# G2-2 affine global frozen/raw rectangle composition audit

The types match exactly: both the frozen density and `affineCoupledDensity`
are `R × R → ENNReal`, integrated against `(volume : Measure R).prod volume`
on `affinePhysicalRectangle`. The existing ambient COV has exactly that
right-hand side. The composed statement is therefore an equality, with no
new measurability or selected-chart premise.

It is not a canonical-cell, strict-IFT, live inverse-COV, or tail theorem.
