# Parabolic-dynamics proof audit for the QTDS manuscript

Status: internal mathematical audit completed on 2026-09-26. An independent
human mathematical reading has **not** occurred and remains an author gate.
This record uses the first-stage manuscript identities and estimates only.

## Dependency map

| New claim | First-stage input | New step |
| --- | --- | --- |
| Sharp scalar rate and parity sign | Exact basin \((-1,2)\), \(p^2(y)=y(1-2y^2+y^3)\) | Reciprocal-square increment tends to \(4\) |
| Two-dimensional parity vector | Bounded-profile exact basin, \(x_n=y_{n-1}g(x_{n-1})\) | \(x_n/y_n\to-g(0)\) |
| Fixed-noise conditional parity laws | Positive ambient density, countability of \(E\) | Almost-sure limits and bounded convergence |
| Half-and-half small-noise weights | Sheet normal rescaling, \(Z_{g,\epsilon}/\epsilon\to A_g\), global selection | Split the even normal Gaussian at \(u=0\) |
| Noncommuting iterated limits | Fixed-time pushforward selection, basin mass tending to one | Compare two separately proved limit orders |

## Checked calculations and boundaries

With \(z_k=p^{2k}(y_0)\ne0\) eventually small,
\[
z_{k+1}=z_k(1-2z_k^2+z_k^3),\qquad
z_{k+1}^{-2}-z_k^{-2}\longrightarrow4.
\]
Thus \(z_k^{-2}/k\to4\), and for \(n=2k\) or \(2k+1\),
\(n y_n^2\to1/2\). The even sign stabilizes; the odd sign is opposite
because \(p(z)/z=z-1\to-1\). Since \(x_n/y_n\to-g(0)\), the even vector
is \(\sigma(-g(0),1)/\sqrt2\) and the odd vector is its negative.
This pointwise result is false as a sharp asymptotic on
\(E=\bigcup_{j\ge0}p^{-j}(\{0\})\), where an orbit reaches the fixed
point in finite time. The set \(E\) is countable and has zero mass under
every finite-noise absolutely continuous law.

For a fixed \(\epsilon>0\), the ambient law gives positive mass to
\(A^c=\mathbb R\times(-1,2)^c\). The long-time scaled-law theorem
therefore conditions on \(A\). It takes \(k\to\infty\) with \(\epsilon\)
fixed, and uses bounded convergence. It makes no unconditional
full-space scaled-law assertion.

For each half of the sheet tube \(T=\{|y|\le1/2\}\), the substitution
\(y=\epsilon u\) yields half the same limiting Gaussian normal
integral. The integrable majorant
\((2\pi)^{-1}e^{-s^2/2}e^{-u^2/8}\) is unchanged by multiplying by
\(1_{\{u>0\}}\) or \(1_{\{u<0\}}\). Consequently both unnormalised
half-tube masses divided by \(\epsilon\) tend to \(A_g/2\).
The global selection theorem gives \(\mu_{g,\epsilon}(T^c)\to0\);
the exact basin gives \(\mu_{g,\epsilon}(A)\to1\). On \(T\setminus E\)
the eventual even sign equals the initial sign. Hence both conditional
weights tend to \(1/2\).

The long-time-then-small-noise limit is the symmetric pair
\((\delta_{v_g}+\delta_{-v_g})/2\). For each fixed positive integer
\(n\), the small-noise limit of the basin-conditioned law pushed by
\(\sqrt n F_g^n\) is \(\delta_{p_0}\); subsequently taking \(n\to
+\infty\) leaves \(\delta_{p_0}\). The two are distinct because the
second coordinate of \(v_g\) is \(1/\sqrt2\). No joint \(n,\epsilon\)
asymptotic follows from this comparison.

## External review request

An independent reader should check: the reciprocal-square constant,
whether \(E\) covers every finite-capture orbit, parity indexing in the
fibre component, measurability of the eventual sign, half-tube
domination under the unbounded \(s\) integral, and the conditional
measure in both orders of limits. Do not record this gate as passed until
that review actually occurs.
