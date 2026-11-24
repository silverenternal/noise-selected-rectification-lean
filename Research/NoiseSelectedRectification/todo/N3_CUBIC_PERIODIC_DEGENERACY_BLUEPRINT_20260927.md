# Cubic periodic test: a necessary transverse-rank hypothesis

Consider the new smooth map \(F_3(x,y)=(y\sin^3(\pi x),y(y-1))\). Its zero fibre is the noncompact line \(y=0\) together with every \((n,1)\), \(n\in\mathbb Z\). At each isolated zero the horizontal derivative vanishes, unlike the regular sine example.

In the box \(|x|\le t, |y-1|\le t^3\), with \(0<t\le1/4\), the elementary sine bound gives \(|F_3(x,y)|^2\le 17000t^6\). The Gaussian prior is bounded below by a positive constant, and the likelihood at noise \(\varepsilon=t^3\) is bounded below by \(e^{-8500}\). The box has area \(4t^4\). Thus its genuine Gaussian-weighted mass is at least \(c t^4=c\varepsilon^{4/3}\), so dividing by \(\varepsilon^2\) diverges. This disproves a uniform isolated-branch order-\(\varepsilon^2\) conclusion when horizontal derivative nondegeneracy is omitted. The full evidence also has a sheet term of order \(\varepsilon\); the local lower bound does **not** by itself disprove a finite full-evidence second-order remainder after subtracting the sheet coefficient, which requires a separate isolation/upper-bound argument.

Lean plan: certify exact zero fibre, horizontal derivative vanishing, pointwise residual bound, Gaussian box mass and divergence. No asymptotic is installed as a hypothesis.

Status: all five items are proved in `N3CubicPeriodicDegeneracy20260927.lean`, including disjointness of the shrinking isolated box from the sheet. The focused `lake env lean` check and target `lake build` passed. `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for the zero-fibre, derivative, and divergence theorems. The density uses the existing unnormalized Gaussian weight; multiplying by the positive standard normalization constant preserves the divergence.
