# N2 original selected chart images: earlier-owner and multiplicity bridge

`N2PeriodicSelectedImageMultiplicityBridge20260927.lean` proves six checked
integration statements. The first two are generic countable image lemmas:
if measurable chart images have pointwise occupancy at most `M` and each
image density is bounded by `C*g` for one measurable common image-side
function `g`, then their summed lintegrals are bounded by
`C*M*∫⁻g`. The actual-allocation specialization applies this precise
conditional consumer to `selectedCellChartImage` of the original canonical
periodic allocation; neither occupancy nor the common density is silently
produced.

The other three actual sheet-cell theorems use the already proved
`N2PeriodicOriginalSheetProjectionOwnerTransfer20260927`: each genuine
sheet-centred selected chart image is the union of pieces labelled by
**earlier actual sheet owners** of the inverse point's horizontal
projection. The nonnegative image integral is at most the sum over those
pieces, and a countable theorem assembles this on any subtype of explicitly
sheet-centred indices. It never treats isolated-labelled indices as sheet
centres and does not claim the earlier-owner pieces are disjoint.

The missing geometric producers are a **uniform image-side occupancy bound**
for these cross-index projected pieces and a **single measurable common
image-side majorant** arising from the projected intrinsic `G_q` charge.
Source-cell disjointness alone does not imply either condition after
index-dependent chart maps. The result therefore does not yet prove a
finite integrated all-cell `G_q` likelihood budget or N2 closure.

Focused verification from the repository root:
`lake env lean Research/NoiseSelectedRectification/N2PeriodicSelectedImageMultiplicityBridge20260927.lean`
passed. Six printed theorem axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`; no project `sorry` or axiom is used.
