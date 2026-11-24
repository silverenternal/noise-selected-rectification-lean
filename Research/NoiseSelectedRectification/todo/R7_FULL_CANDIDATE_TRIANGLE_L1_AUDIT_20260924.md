# R7 full/candidate triangle-L1 audit

`R7FullCandidateTriangleL1Bridge20260924` formalizes a strict bridge for a
future full-posterior-to-uniform proof.  On the literal physical product
reference, if `u` is integrable, it proves

\[
 d(P,u)\le \Pr_P(H^c)+d(Q_H,u),
\]

where `P` is the full normalized physical posterior and `Q_H` is the
**separately normalized selected-head candidate**.  The leading error is the
already established exact omitted-head posterior mass.

The theorem does not supply `u`, prove it is uniform, establish convergence of
`d(Q_H,u)`, or transport a comparison across a different/moving reference.
Thus it does not prove full posterior convergence or conventional TV.  In
particular, replacing `P` by `Q_H` in any full-uniform audit is invalid; the
omitted-mass term is mandatory.
