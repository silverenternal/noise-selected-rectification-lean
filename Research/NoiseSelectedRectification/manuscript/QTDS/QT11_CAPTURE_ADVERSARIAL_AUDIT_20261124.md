# QT11 capture layers: model-assisted adversarial mathematical audit

Date: 2026-11-24. This is a model-assisted check, not independent human
mathematical review or formal verification. The exact reviewed source is
`working-review-draft/scalar-capture-review.tex`, SHA-256
`9ad3d8593d00bc0f7933584bebf81f1e200fe336e366a239983870a9950d0c4a`.
The figure generator was read as an auxiliary cross-check. No manuscript
files were changed in this audit.

## Findings

No counterexample or missing assumption was found in the two propositions
under their stated scalar and planar scope. The checks below give explicit
quantifiers and constants for the particularly sensitive steps; they are
not a substitute for the required human review.

1. **Inverse layers and hitting times.** On `[1,2)`, the positive inverse
   `R(t)=(1+sqrt(1+4t))/2` satisfies `t<R(t)<2`, so `r_j` increases to
   2. The other preimage of `r_j` is `1-r_{j+1}`. Every reflected point
   with index at least one is at most `1-r_1 < -1/4`, strictly below the
   range of `p`, and so acquires no real preimages at any subsequent
   inverse step. Starting with `p^{-1}(0)={0,1}`, an induction leaves
   precisely `{0} union {r_j,1-r_j : j>=0}`; the only duplicate is
   `1-r_0=0`. Strict ordering of the `r_j` proves first hit `j+1` for
   `r_j` and `1-r_j` when `j>=1`, while `0` has first hit 0. The
   endpoints `-1` and `2` do not hit 0: `p(-1)=2=p(2)`.
2. **Parity, including open endpoints.** For `0<y<1`,
   `0<p^2(y)=y(1-2y^2+y^3)<y`; the limit is zero, so all even iterates
   are positive. For each `j>=0`, both intervals
   `(r_j,r_{j+1})` and `(1-r_{j+1},1-r_j)` map bijectively onto
   `(0,1)` if `j=0`, and onto `(r_{j-1},r_j)` if `j>=1`. Their eventual
   even-time signs are therefore `(-1)^(j+1)` because, once inside
   `(0,1)`, consecutive signs alternate indefinitely. These open
   intervals and `(0,1)` cover the complement of the capture points in
   `(-1,2)`. At capture points the sign limit is 0, not either of the
   interval signs, justifying their exclusion.
3. **Planar and scalar first hits.** If `k` is the *first* scalar hit,
   no earlier planar point can be `(0,0)`. At time `k` the point is
   `(x_k,0)` and the next is `(0,0)`, regardless of `g`. Hence the planar
   first hit is exactly `k` if `x_k=0`, and exactly `k+1` otherwise. This
   includes `k=0`: `(0,0)` is hit at time 0 and `(x_0,0)` with `x_0!=0`
   at time 1. There is no converse assertion that the first-hit times
   must agree.
4. **Uniform delay constants.** For `1<y<2`, put `d_n=2-p^n(y)` and
   let `N=min{n:p^n(y)<=1}`. Before `N`, `0<d_n<1` and
   `d_{n+1}=3d_n-d_n^2>=2d_n`; therefore `N` is finite and
   `sum_{n<N} d_n < 2`. At the stopping step `1<=d_N<2`. Since
   `log(1-x)>=-3x/2` for `0<=x<=1/3`, the exact product gives
   `e^-1 <= product_{n<N}(1-d_n/3) <= 1`. Consequently the stronger
   explicit bound
   `log_3(1/d_0) <= N < log_3(2e/d_0)` holds uniformly for all
   `1<y<2`. In particular, for `j>=1`, `N(r_j)=j` yields
   `3^-j <= 2-r_j < 2e 3^-j`. Thus the displayed `O(1)` and `Theta`
   do not rely on an unproved limit or unbounded rounding error.
5. **Negative endpoint.** For `y=-1+d` with sufficiently small `d>0`,
   `p(y)=2-3d+d^2` belongs to `(1,2)`. After the forced first step the
   positive-endpoint bound applies with initial gap `3d-d^2`, giving
   `1+N(p(y))=log_3(1/d)+O(1)`. The statement concerns the first entry
   after the initial step into `(-infinity,1]`; the initial value itself
   already lies in that set, so retaining this qualification matters.

The figure generator's represented layers and numerical midpoint sign
checks match these index conventions, and its shaded regions are expressly
only base-coordinate projections. Its finite floating-point checks do not
prove the infinitely many layers or the delay estimates. No claim about
first entry into an arbitrary planar neighborhood follows from item 4.

After this audit, the Figure 2 block and introductory paragraph were moved
after the second proposition's proof. The propositions and proofs were not
changed; the source hash above identifies the audited pre-move file.
