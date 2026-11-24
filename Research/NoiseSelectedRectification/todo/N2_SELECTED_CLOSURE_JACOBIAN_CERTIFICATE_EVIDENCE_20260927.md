# Forward chart determinant floor on the original selected owner closure

`N2SelectedClosureJacobianCertificate20260927.lean` proves that the original allocated owner cell's canonical positive determinant floor extends to every point of its closure as a lower bound on the actual full forward square-chart Jacobian. The proof uses the actual owner-to-canonical-source inclusion and continuity of the derivative/Jacobian; it does not substitute another atlas. Thus this full square-chart Jacobian cannot degenerate along owner-boundary limits.

This is not yet the needed lower bound on the **tangent zero-section area density**. A quantitative block relation between full chart determinant and tangent inverse Jacobian, or an appropriate graph-coordinate `J_tan ≥ 1` theorem, remains to be proved on the whole owner. Focused Lean compilation and printed-axiom inspection passed; aggregate checks are recorded in `05_execution_ledger.md`.
