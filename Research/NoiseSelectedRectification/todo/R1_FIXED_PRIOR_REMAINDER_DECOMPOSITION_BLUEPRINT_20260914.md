# R1-S actual remainder decomposition

At noise `epsilon_n`, define the continuous baseline evidence and atomic
terms

```text
B_n = integral_[0,1] likelihood_(epsilon_n)(x) dx,
A_(n,k) = b_k likelihood_(epsilon_n)(a_k).
```

The first target is the exact identity
`rawEvidence n = B_n + sum_k A_(n,k)`, rather than a heuristic separation of
an infinite atomic measure.  It supplies a finite- and tail-truncation
interface for the requested estimate.

The continuous baseline has now been checked against the exact full-line
Gaussian mass `sqrt(pi / (1 / (2 epsilon_n^2)))`. Analytically this is
`sqrt(2*pi)*epsilon_n`, hence it has the intended
`exp(-s_n)/sqrt(s_n)` scale. The scalar comparison is now proved with the
original constant: `B_n <= 2 exp(-s_n)`. Its proof uses `pi < 4 <= s_n` and
a nonnegative square comparison, so no decimal approximation is involved.

The next target remains to split that convergent series around `k=n`, prove
`B_n + sum_(k<n) A_(n,k) <= 3 exp(-s_n)`, and prove
`sum_(k>n) A_(n,k) <= 2 exp(-2 s_n)`.  Together with
`A_(n,n)=selectedMass n`, these are exactly the candidate upper bound.  No
such inequality is assumed or claimed by this node.

The first later term is now checked exactly:
`A_(n,n+1) <= exp(-2 s_n)`. The remaining tail task is a separate reindexed
geometric-series bound for `k >= n+2`; it is not being conflated with this
one-term statement.

The required reindexed pointwise envelope is also checked:
`A_(n,n+1+j) <= exp(-2s_n) exp(-j)`. It follows from the discrete growth
lemma `4^(j+1) >= 4+j` and `s_n >= 4`. The remaining work is solely the
standard tsum comparison and the exact conversion from an index tail to this
`j`-series.
