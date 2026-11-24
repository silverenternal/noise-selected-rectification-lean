# QT11/QT12 independent technical note — 2026-11-24

Scope: analytical check against `outputs/QTDS_Submission_Package/upload-candidate/main.tex`, not an independent human review, not a novelty determination, and not a verification of the submission-ready working draft. The `working-review-draft/main.tex` stated in the task record was absent at this review. The arguments below are proposed text and require editorial/source checking before integration.

## QT11: exact scalar capture layers and eventual parity

Let `p(y)=y(y-1)` and `r_0=1`, `r_{j+1}=(1+sqrt(1+4r_j))/2`. Then `r_j` strictly increases to 2 and `p(r_{j+1})=r_j`. The complete scalar finite-capture set inside `(-1,2)` is

\[
 E=\{0\}\cup\{r_j,1-r_j:j\ge0\}.
\]

Here `1-r_0=0` is the one duplicate. For `j>=0`, `r_j` first hits 0 at iterate `j+1`; for `j>=1`, `1-r_j` also first hits 0 at `j+1`, whereas `0` first hits at iterate 0. The reason is that the only inverse roots of `a>=0` are `(1±sqrt(1+4a))/2`, and the only scalar preimages of zero are 0 and 1. At each successive inverse step the newly generated roots are `r_{j+1}` and `1-r_{j+1}`; taking preimages of already-counted 0 contributes no new point. Limits are outside the open basin, and the same recursion lists every finite inverse level. In the plane, after the scalar first hits zero the next iterate is `(0,0)`; it can hit `(0,0)` at that scalar hitting time only if the corresponding fibre coordinate is also zero. Therefore a claimed *exact planar first hitting time* requires a condition on `g` and the fibre history.

Write `sigma(y)=lim_k sign(p^{2k}(y))` as in the existing manuscript. It is `+1` on `(0,1)`. For each `j>=0`, it equals `(-1)^{j+1}` on both

\[
 (r_j,r_{j+1})\quad\text{and}\quad(1-r_{j+1},1-r_j).
\]

Indeed `p` maps each of these intervals bijectively onto `(r_{j-1},r_j)` when `j>=1`, and onto `(0,1)` when `j=0`. Each scalar step flips the eventual *even-time* sign, because all sufficiently late successive nonzero iterates have opposite sign. Equivalently use `p(1-y)=p(y)` for the reflected pair. The listed intervals, `(0,1)`, and `E` cover the open basin.

**Boundary delay, precise observable.** Let `N(y)=min{n>=0:p^n(y)<=1}` for `y in (1,2)`. Then

\[
 N(y)=\log_3\frac1{2-y}+O(1) \quad(y\uparrow2).
\]

For `y=-1+d`, `d>0` small, define `N_-(y)=1+N(p(y))`. Then the same bound holds with `d=y+1`. This is a *first entry to the fixed scalar set* `(-infinity,1]`, not automatically a first entry to an arbitrary planar neighbourhood. Proof: set `d_n=2-p^n(y)` until `d_n>=1`. The exact recurrence `d_{n+1}=3d_n-d_n^2` and `0<d_n<1` give `2d_n<=d_{n+1}<=3d_n`, so `sum_{n<N} d_n<=2`. Hence

\[
 d_N=3^N d_0\prod_{n<N}(1-d_n/3),\qquad
 e^{-1}\le\prod_{n<N}(1-d_n/3)\le1,
\]

where the lower bound follows from `log(1-x)>=-3x/2` for `0<=x<=1/3`. At crossing `1<=d_N<=3`, which gives the stated `O(1)` uniformly. For the negative endpoint `2-p(-1+d)=3d-d²`. Also `2-r_j=Theta(3^{-j})`: apply the same product bound to the reversed orbit `r_j,r_{j-1},...,r_0` or use the recurrence `2-r_{j-1}=3(2-r_j)-(2-r_j)^2`; the final crossing is `r_0=1`. Rounding makes an exact constant-free equality in general inappropriate.

**Editorial disposition:** scalar capture classification and signs are suitable for a compact proposition, subject to independent check. The boundary-delay estimate is supportable only with its exact stopping-set definition; its relevance to the selected path story should be weighed against space. Do not imply an exact planar hitting classification or an unqualified planar `log_3` entrance time. The verified classification appears mathematically elementary; no novelty assertion follows.

## QT12: finite-window parameter/noise scaling

Let `p_lambda(y)=y(y-1-lambda)`, `F_{g,lambda}(x,y)=(yg(x),p_lambda(y))`, `lambda=theta epsilon²`, and let `theta` vary in any fixed compact interval `[-M,M]`. Set `u_j=epsilon^{-1}p_lambda^{2j}(epsilon u)`. Direct expansion gives the exact recursion

\[
\begin{aligned}
 u_{j+1}=u_j+2\epsilon^2(\theta u_j-u_j^3)
 +\epsilon^3(\theta u_j^2+u_j^4)
 +\epsilon^4(\theta^2u_j-2\theta u_j^3)
 +\epsilon^5\theta^2u_j^2.
\end{aligned}
\]

With physical time mesh `t_j=2j epsilon²`, the limiting vector field is `b_theta(u)=theta u-u³`, not `2b_theta`. For each fixed `R,T,M`, solutions of `v'=b_theta(v)` with `|v(0)|<=R` are uniformly bounded on `[0,T+1]` (outside `|v|>sqrt(M+1)`, the vector field points inward). The recursion is Euler with one-step error `O_{R,T,M}(epsilon³)` on a common compact set. A stopping-time bootstrap plus discrete Gronwall gives uniformly in `|u|<=R`, `|theta|<=M` and `t_j<=T`,

\[
 |u_j-\Phi^\theta_{t_j}(u)|=O_{R,T,M}(\epsilon).
\]

The odd value is exactly `epsilon^{-1}p_lambda(epsilon u_j)=-u_j+epsilon u_j²-theta epsilon²u_j`, so the odd path tends to the negative flow. The sign and factor hold for all three signs of theta. The closed form, valid also at theta=0 by continuity, is

\[
 \Phi_t^\theta(u)=\frac{u e^{\theta t}}{\sqrt{1+u^2(e^{2\theta t}-1)/\theta}},\qquad
 \Phi_t^0(u)=\frac{u}{\sqrt{1+2tu^2}}.
\]

For globally bounded `g` continuous at 0, the fibre alignment is uniform in **all** initial `x_0`: for `n>=2`, bounded base coordinates imply `x_{n-1}=O(epsilon)`, and

\[
 \frac{x_n+g(0)y_n}{\epsilon}
 =\frac{y_{n-1}}{\epsilon}\bigl(g(x_{n-1})-g(0)\bigr)
   +g(0)\frac{y_{n-1}+y_n}{\epsilon}\longrightarrow0
\]

uniformly on the stated compact data and time window. As in the existing theorem, use shifted paths at iterates `2j+2` and `2j+3`: starting at unshifted iterate 0 would wrongly require `x_0/epsilon` to be tight. The shift in physical time is `O(epsilon²)` and the interpolated limits are `(−g(0),1)Phi^theta_t(u)` and its negative.

### Moving-likelihood initial law: a concrete route

Let `mu_{epsilon,lambda}` denote the normalized full-plane standard-Gaussian law with likelihood `exp(-(y²g(x)²+p_lambda(y)²)/(2epsilon²))`. Assume the original manuscript hypotheses and `g` globally bounded. The following comparison avoids any hidden uniformity of the original theorem. For `|lambda|<=M epsilon²`, the mean-value theorem and `|z|exp(-z²/2)<=C exp(-z²/4)` yield, between the two scalar exponents,

\[
 |e^{-p_\lambda(y)^2/(2\epsilon²)}-e^{-p_0(y)^2/(2\epsilon²)}|
 \le C_M \frac{|\lambda y|}{\epsilon}
 \sup_{|a|\le M\epsilon²} e^{-p_a(y)^2/(4\epsilon²)}.
\]

After dropping the common factor `exp(-y²g(x)²/(2epsilon²))<=1`, integration against the standard Gaussian density gives a bound `O_M(epsilon²)`: uniformly for small epsilon, the remaining weighted `y` integral is `O(epsilon)`. To see this, split into fixed disjoint neighborhoods of 0 and 1 and their complement. In each neighborhood the relevant simple root of `p_a` varies by `O(epsilon²)` and its derivative stays uniformly bounded away from 0, so a uniform change of variable gives `O(epsilon)`; the complement is exponentially small, with Gaussian domination at infinity. The original normalizer is `A_g epsilon+o(epsilon)` with `A_g>0`. Consequently the total-variation distance between the *normalized full-plane* perturbed and unperturbed measures is `O_M(epsilon)` (or `o(1)` if only the first-order normalizer is used). Therefore `(X_0,Y_0/epsilon)` under the moving likelihood converges to the same `H_g` as in the existing theorem, even though the other hitting height is `1+theta epsilon²`.

Combining this initial convergence, compact truncation, and the deterministic compact-uniform approximation yields the joint finite-window even/odd path law with random initial `(S,U)~H_g`. This is an **unconditional** law on the full plane. It is valid for any fixed theta, or uniformly for theta in a fixed compact set at the deterministic-estimate level. A joint law for varying theta additionally requires theta to converge, or explicit parameter-valued convergence. Conditioning on the old basin is unnecessary and is not automatically the perturbed basin.

### Exact two-cycle check

For `lambda>0`, the two non-fixed points solve `y²-lambda y-lambda=0`, hence

\[
 y_\pm=(\lambda\pm\sqrt{\lambda²+4\lambda})/2.
\]

Their cycle multiplier is `p_lambda'(y_+)p_lambda'(y_-)=1-4lambda-lambda²`, so it is attracting for `0<lambda<sqrt(6)-2`, and the scaled cycle tends to `±sqrt(theta)` when `theta>0` and `lambda=theta epsilon²`. For `lambda=0` the points coalesce; for negative small lambda no real nonzero cycle exists. These facts do **not** by themselves establish an infinite-time limit interchange with epsilon.

**Editorial disposition:** the finite-window theorem has a complete candidate derivation within these explicit hypotheses, but has not been compiled, checked against primary-source bifurcation literature, compared with the author's intended candidate, or independently reviewed. Avoid presenting it as submission-ready or a novelty claim. In particular, first verify whether the current journal manuscript has room and whether H+6 review and external review can actually be completed; otherwise use the task's fallback.
