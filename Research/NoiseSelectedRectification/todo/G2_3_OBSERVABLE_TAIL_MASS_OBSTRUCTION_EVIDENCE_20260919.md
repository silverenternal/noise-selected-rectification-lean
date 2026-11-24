# G2-3 observable-tail mass obstruction (2026-09-19)

`G2_3ObservableTailMassObstruction20260919.lean` is a kernel-checked abstract
obstruction. It assumes an admissible unit bounded-Lipschitz observable whose
law/head discrepancy is eventually strictly positive along the punctured
neighbourhood filter. It then proves that tailMass = 0 alone cannot imply the
observable-wise estimate `|discrepancy| ≤ 0`.

The result does not instantiate an NSR-S posterior. It identifies the missing
G2-3 interface: signed law/head reassembly or an explicit observable
 domination theorem. It therefore leaves G2-3 `in_progress`.

Final validation: FlowA 9502 jobs; trusted boundary 12644 declarations;
coverage 368 cited / 852 closure; missing and uncovered both zero.
