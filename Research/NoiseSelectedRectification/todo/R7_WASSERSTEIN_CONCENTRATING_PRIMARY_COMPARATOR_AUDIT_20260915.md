# R7 concentrating-measure Wasserstein primary-comparator audit (2026-09-15)

Status: **passed as a bounded theorem-page comparison; priority remains
unverified.** This record does not assert exhaustiveness, originality, Q2 fit,
or submission readiness.

## Recovered source

Mareike Hasenpflug, Daniel Rudolf, and Bjorn Sprungk, *Wasserstein convergence
rates of increasingly concentrating probability measures*, arXiv:2207.08551v2
(8 Dec 2023), DOI `10.1214/23-aap2040`.

The author manuscript was recovered on 2026-09-15 from

```text
https://arxiv.org/pdf/2207.08551
```

It is an unencrypted 29-page PDF with SHA-256

```text
57f9b9dfe8cb1d62644c4257d80ead549237aa2174496ebbf6d364bf68b2e375
```

The rendered source was read at printed pp. 1--2 and 6--9, containing its
normalized law, Assumption 3.1, Theorems 3.6 and 3.8, and their stated
Wasserstein conclusions.

## Compared objects

The source defines normalized measures

```text
mu_n(dx) = Z_n^(-1) exp(-n ell(x)) mu_0(dx)
```

and gives `p`-Wasserstein convergence to a measure supported on global minima.
Thus it is close to R7 on the normalized concentrating-probability object.

R7 has an attained zero set `R x {0}`, whose normal quadratic coefficient is
positive at finite base points but tends to zero at infinity. Its displayed
conclusions are exact normalizer/sign asymptotics and escape-coordinate plus
residual-coordinate total variation for explicit Gaussian families.

## Exact theorem comparison

| Source locator | Printed content | R7 comparison |
| --- | --- | --- |
| p. 1, abstract and display (1) | The source studies normalized `exp(-n ell)` probability measures, allowing infinitely many minimizers only when they form a finite union of compact manifolds. | The normalized-law feature is shared, but `R x {0}` is noncompact. |
| pp. 6--7, Assumption 3.1(M),(T),(P) and Remarks 3.3--3.4 | The minimum set is a finite union of pairwise disjoint compact manifolds. For every sufficiently small tube radius, `inf ell` outside their union of tubes is strictly positive. Projected normal Hessians are positive definite at every point. | R7 fails (M) literally. It also fails (T): every fixed ambient tube complement contains `(x,y)` with arbitrarily large `|x|` and arbitrarily small phase, because the normal coefficient tends to zero. R7 satisfies the stated pointwise content of (P) at each finite zero-line point, but the zero-line infimum is zero; (M) and (T) already prevent source instantiation. |
| pp. 7--8, Theorem 3.6 | Under Assumption 3.1, gives `W_p(mu_n,mu) <= K n^(-1/(2p))`. | Its hypotheses are not instantiated by R7; its conclusion is Wasserstein convergence to a tight measure on compact minimizer components, not R7 escape-coordinate TV. |
| pp. 8--9, Theorem 3.8 | Adds a convergence-from-below condition and gives `W_p(mu_n,mu) <= K n^(-1/2)`. | The compact-minimum hypotheses remain in force and no escape-coordinate, residual-coordinate, or TV conclusion is stated. |

## P/U/N/S screen

| Feature | Source at checked scope | R7 consequence |
| --- | --- | --- |
| P: normalized concentrating probability law | yes | direct contextual overlap only |
| U: attained noncompact minimum fibre or escape along it | no | finite union of compact minimum manifolds is required |
| N: normal coercivity may deteriorate at infinity | no at theorem scope | (P) is pointwise, but (M) and (T) impose compact/tube-tail geometry that rules out R7's degeneration |
| S: escaped-coordinate law or TV | no | the source gives Wasserstein convergence to a compact-minimum limit |

## Disposition

This is a finite theorem-level non-inclusion for the displayed assumptions and
conclusions. It does not rule out another theorem in the source or literature
with a noncompact, tail-degenerate minimum fibre. R7 remains
`priority_unverified`.
