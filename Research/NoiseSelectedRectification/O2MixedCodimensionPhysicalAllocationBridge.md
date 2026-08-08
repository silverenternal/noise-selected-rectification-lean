# O2 mixed-codimension physical allocation witness

Status: **Lean-certified witness-level closure of tube allocation, normal
trace, and actual posterior-law reassembly for one nonlinear map.** It is not
a general clean-fibre/coarea theorem.

`P1MixedCodimensionPhysicalAllocation.lean` works with the actual polynomial

\[
F(x,y)=(xy,\;y(y-1)).
\]

Its zero fibre has the noncompact codimension-one sheet \(y=0\) and the
isolated codimension-two point \((0,1)\). The two convenient half-width
normal windows meet on their physical boundary. Treating them as a formal
sum of chart integrals would therefore risk double counting.

The module allocates literal Borel ambient cells instead:

\[
B_0=\mathbb R\times[-\tfrac12,\tfrac12],\qquad
B_1=\bigl(\mathbb R\times[\tfrac12,\tfrac32]\bigr)\setminus B_0,
\]

with all later countable cells empty and cemetery
\((B_0\cup B_1)^c\). Lean proves that these cells are measurable and
pairwise disjoint, and that their countable union is exactly the displayed
physical tube union. The real low-energy cover of the polynomial residual
lands in that union; hence the literal cemetery has the derived energy gap
\(\lVert F\rVert^2\ge 1/16\). No `complementMass` scalar or `Summable`
envelope is assumed.

It also proves the relevant normal-trace facts directly. For every fixed
\((s,w)\), \((s,\epsilon w)\) eventually belongs to \(B_0\); for every
fixed isolated normal coordinate \((u,v)\),
\((\epsilon u,1+\epsilon v)\) eventually belongs to \(B_1\). Thus the
actual allocation resolves the cross-stratum window incidence before any
asymptotic integral is taken.

Finally, the exact finite-noise `withDensity` posterior is put through the
same allocation. Every bounded-Lipschitz observable has a certified identity
as the sum of the allocated sheet numerator, allocated isolated-tube
numerator, and literal cemetery numerator, divided by the true evidence.
The lower-codimension allocated-cell mass is separately proved to vanish
against the true normalized posterior, as is the literal cemetery mass. The
existing full rescaled posterior-law theorem is then transferred to this same
pushforward law.

The result demonstrates that the O2 allocation/trace/incidence requirement
is non-vacuous for an actual variable-codimension nonlinear inverse problem.
It does **not** establish a common \(G_q\) budget for arbitrary stratified
atlases, nor derive a general nonlinear normal-bundle/coarea disintegration.
