# G1-2 measurable physical-section pullback evidence (2026-09-18)

`G1_2MeasurablePhysicalSectionPullback20260918.lean` proves that a Borel
ambient product subcell has a measurable pullback along a supplied measurable
graph section `y ↦ (sectionMap y, y)`. A continuous section is handled as a
special case.

The theorem is an interface atom only. It does not construct a section from
NSR-S allocation, prove normal-window compatibility, or provide coarea/image
realization. G1-2 remains `in_progress`.

Validation: focused Lean compilation, trusted-boundary registration, and the
full project replay are required after this registration.
