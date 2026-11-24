# Independent review of moving-kernel Gram bridges

The canonical-source agent read both completed Gram modules without editing
or repeating their build. No semantic defect was found.

P2SurjectiveNormalGramContinuity proves N N*=A A* using A*(y) in ker(A)⊥.
Full output rank derives equality of normal-domain/output dimensions, which
is needed for normalGram=sqrt(det(A A*)). Kernel equality is unnecessary.
The result applies on any full-output-rank set, including across pivots;
it is not incorrectly extended to rank-deficient matrices.

P2FixedPivotNormalGramContinuity treats actual Gram–Schmidt formulas on the
subtype normalPivotCell. Active vectors have proved nonzero norm before any
inverse/division continuity is used. Inactive terms are identically zero
on that entire cell. The intrinsic Gram identification uses an actual normal
orthonormal basis and a proved dimension equality, including empty pivot
and rank-zero conventions. Its endpoint is ContinuousOn one pivot cell,
not ambient ContinuousAt or gluing across all equal-rank pivot cells.
