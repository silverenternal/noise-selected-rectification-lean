# O2 projected residual versus original clean fibre

Status: **local conditional Lean bridge plus external differential-topology
step.** This note does not assert a nonlinear coarea formula, a countable
atlas, or a posterior-law theorem.

## The precise gap

Fix \(x_0\), put \(A=DF(x_0)\), let
\(P_A:\mathbb R^m\to\operatorname{range}A\) be orthogonal projection, and
write

\[
G_{x_0}(z)=P_A F(z).
\]

`P1ProjectedDerivativeRankChart.lean` proves that \(DG_{x_0}(x_0)=P_AA\) is
surjective onto \(\operatorname{range}A\), and that
\(\ker(P_AA)=\ker A\). Hence its IFT chart is genuine. It does **not** follow
from this alone that

\[
F(z)=F(x_0)\quad\Longleftrightarrow\quad
G_{x_0}(z)=G_{x_0}(x_0). \tag{E}
\]

The forward implication is automatic. The reverse fails without a clean
fibre condition: \(F(u,v)=(u,v^2)\) at the origin has rank one, while its
original zero fibre is the point \((0,0)\) and the projected fibre is the
whole line \(\{u=0\}\).

## What is formally proved

`P1ProjectedFibreCompatibility.lean` gives the exact, non-circular interface:

- `ProjectedFibreCompatibilityOn F x₀ U` is the only missing implication in
  (E), restricted to \(U\).
- Under it, Lean proves literal set equality
  \(U\cap F^{-1}(F(x_0))=U\cap G_{x_0}^{-1}(G_{x_0}(x_0))\).
- A local factorization \(F=h\circ G_{x_0}\) on \(U\) is a sufficient
  condition. No injectivity of \(h\) is needed for this implication.
- On the actual source of the projected IFT chart, that compatibility gives
  original-fibre membership iff first-coordinate equality.

These are implication theorems only; Lean has **not** proved that an arbitrary
clean fibre supplies the compatibility condition.

## External clean-fibre bridge required for O2

Use the following standard local hypothesis at \(x_0\), with
\(c=F(x_0)\) and \(r=\operatorname{rank}DF(x_0)\): there is an ambient
neighbourhood \(V\) for which \(S=F^{-1}(c)\cap V\) is an embedded
\(C^1\) submanifold of dimension \(d-r\), and

\[
T_zS=\ker DF(z)\qquad(z\in S). \tag{CF}
\]

Because \(G_{x_0}\) is a submersion at \(x_0\), its local fibre
\(N=G_{x_0}^{-1}(G_{x_0}(x_0))\) is an embedded \(d-r\)-submanifold with
\(T_{x_0}N=\ker DF(x_0)\). The inclusion \(S\subset N\) has equal tangent
spaces at \(x_0\). The manifold inverse-function theorem applied to this
same-dimension inclusion makes \(S\) relatively open in \(N\) near \(x_0\).
After shrinking an ambient neighbourhood \(U\), this is exactly (E) on
\(U\), i.e. the Lean compatibility predicate.

An alternative stronger route is constant rank of \(F\) on an ambient
neighbourhood. The constant-rank normal form supplies local coordinates in
which \(F\) is \((u,v)\mapsto(u,0)\). One must still check that the *fixed*
projection \(P_A\) is locally invertible on that image chart; a second IFT
then yields the factorization route. One may not simply identify the
constant-rank coordinate \(u\) with \(P_AF\).

For the normal-form theorem, see Theorem 2.16 of
[Gualtieri, *Topology I: Smooth Manifolds* lecture notes](https://www.math.toronto.edu/mgualt/courses/18-1300/docs/18-1300-notes.pdf).
The result remains external until its manifold/submanifold proof is formalized
in the pinned Mathlib tree.

## Formalization blocker and next admissible step

The pinned Mathlib search finds the strict finite-dimensional IFT used by the
existing chart modules, but no constant-rank theorem or embedded-submanifold
tangent/inclusion theorem for this Euclidean clean-fibre step. Therefore it
would be false provenance to mark (CF) \(\Rightarrow\) compatibility as a
Lean theorem today.

The next legitimate formal task is narrowly scoped: introduce a
finite-dimensional embedded clean-level object with its tangent chart,
formalize the equal-dimension local-open inclusion lemma, and derive
`HasLocalProjectedFibreCompatibility`. Only after that can rank-selected
charts be promoted to original-fibre atlas cells; coarea, chart overlap,
noncompact domination, and posterior disintegration remain independent O2
obligations.
