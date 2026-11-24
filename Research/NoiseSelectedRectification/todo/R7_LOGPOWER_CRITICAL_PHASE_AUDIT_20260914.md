# Independent audit: R7 log-power critical phase

Status: **passed for the displayed explicit family.**  This independent
audit checks the standalone proof source
`manuscript/r2_beta_phase/log_tail_logpower_critical_phase_standalone.tex`.
It does not establish a theorem for general slowly varying coefficients, and
it supplies neither a priority result nor a submission-readiness result.

## Scope checked

Let `X,Y` be independent standard Gaussians, let `L=log(1/epsilon)`, and

```text
b(t) = log(e+t),
a(x) = exp(-x^2/2) sqrt(1+x^2),
c_eta(x) = b(x^2)^eta,
F_eta(x,y) = a(x)c_eta(x)y.
```

The audit covers every fixed real `eta`, as `epsilon` tends to zero.  The
posterior tilt is exactly `exp(-F_eta^2/(2 epsilon^2))`.

## Atom-by-atom verification

| atom | audit result | check |
|---|---|---|
| Exact `Y` integral | **pass** | Conditional Gaussian integration gives `(1+a(x)^2 c_eta(x)^2/epsilon^2)^(-1/2)`.  With `t=x^2`, factoring `epsilon exp(t/2)/[sqrt(1+t)b(t)^eta]` gives exactly `Z_eta=epsilon K_L/sqrt(2 pi)` and `K_L=int w_eta D_L`. |
| Cutoff and its `2 eta` term | **pass** | `epsilon^2/(a^2c_eta^2)=exp(t-2L-log(1+t)-2 eta log b(t))`; the square of `c_eta` is the source of the required `2 eta`.  The cutoff equation follows. |
| Cutoff expansion | **pass** | On `[L,4L]`, the cutoff function has derivative `1-1/(1+t)-2 eta/((e+t)b(t))=1+o(1)` uniformly, and its endpoint values straddle `2L`.  Substitution in `T=2L+log(1+T)+2 eta log b(T)` gives `T=2L+log(2L)+2 eta log log(2L)+o(1)`. |
| `K_L/H_eta(T_L)` for `eta<=1` | **pass** | The transition discrepancy is `o(1)`, hence is `o(H_eta(T_L))` when the latter diverges.  A detailed usable split is recorded below. |
| Tight phase `eta>1` | **pass** | `w_eta` is integrable precisely in this range at infinity, `0<D_L<=1`, and `D_L(t)->1` at each fixed `t`; dominated convergence yields `K_L->H_eta(infinity)`. |
| Divergent `H_eta` constants | **pass** | Since `w_eta(t)=1/(t(log t)^eta)(1+o(1))`, the standard tail comparison gives `H_eta(T)=(log T)^(1-eta)/(1-eta)+O(1)` for `eta<1` and `H_1(T)=log log T+O(1)`. |
| Cumulative-coordinate density and Scheffe | **pass** | The signed `t=x^2`, cumulative `r=H_eta(t)/H_eta(T_L)`, and normal `z=F_eta/epsilon` changes have the displayed density and converge almost everywhere to a probability density. |
| Tight joint density and Scheffe | **pass** | For `eta>1`, the transformed density has limiting base `p_eta(x)phi(z)` and a bounded exponential factor whose base-probability integral tends to one. |

## Cutoff estimate in detail

Write `S_L(T_L)=0`.  For a fixed `eta`, choose `L` large enough that
`S_L'(t)` lies between `1/2` and `3/2` on `[T_L/2,2T_L]`.  There,

```text
1-D_L(t) <= exp(S_L(t))                 when S_L(t)<=0,
D_L(t)   <= exp(-S_L(t)/2)              when S_L(t)>=0.
```

Consequently, after splitting at `T_L-M`, `T_L+M`, the two transition-side
integrals are bounded by a constant times

```text
w_eta(T_L) + integral_0^infinity w_eta(T_L+u) exp(-u/4) du,
```

up to an exponentially small term.  This is `o(1)`, because
`w_eta(T_L)=O_eta((log T_L)^(-eta)/T_L)`.  On the inner region below
`T_L/2`, `S_L(t)<=-cL` outside a fixed head; the fixed head is controlled by
an integrable multiple of `t^(-1/2) exp(-cL)`.  On the outer region above
`2T_L`, the same bounds give an integrable exponentially decreasing tail.
Thus

```text
K_L-H_eta(T_L)=o(1)
```

for `eta<=1`; the weaker relation written in the standalone source already
suffices.  Since `H_eta(T_L)->infinity` exactly for `eta<=1`, this proves
`K_L/H_eta(T_L)->1`.  No unaccounted fixed-width or relative-width strip is
used in this conclusion.

## Exact joint-density check

For each sign, `dx=dt/(2 sqrt(t))`.  Under `z=F_eta(x,y)/epsilon`, the
Jacobian is `dy=epsilon dz/(a(x)c_eta(x))`.  Combining the two Gaussian
densities, the tilt, and the two changes of variables gives

```text
q_L(s,r,z) = H_eta(T_L)/(2K_L) phi(z)
  exp(-exp(S_L(t_L(r))) z^2/2),
```

where `t_L(r)=H_eta^(-1)(r H_eta(T_L))`.  In particular, there is no
residual `c_eta` Jacobian factor.  For fixed `0<r<1`, the asymptotics of
`H_eta` put `t_L(r)` below the cutoff and force `S_L(t_L(r))->-infinity`;
for `r>1` they put it above and force `S_L(t_L(r))->+infinity`.  Together
with `H_eta(T_L)/K_L->1`, this gives the almost-everywhere limiting density

```text
(1/2) 1_(0,1)(r) phi(z).
```

Both the prelimit expression and this expression integrate to one over
`{ -1,+1 } x (0,infinity) x R`; Scheffe's lemma therefore gives the stated
total-variation law.  At `eta=1`, `log log T_L = log log log(1/epsilon)+o(1)`,
so the triple-log normalizer in the source has the stated constant.

For `eta>1`, the direct transformed density is

```text
(H_eta(infinity)/K_L) p_eta(x) phi(z)
 exp(-epsilon^2 z^2/(2a(x)^2c_eta(x)^2)).
```

Its displayed exponential is at most one and tends pointwise to one.
Bounded convergence under `p_eta phi`, together with `K_L->H_eta(infinity)`,
proves almost-everywhere convergence of probability densities.  Scheffe is
therefore applicable here as well.

## Reproduction

From `manuscript/r2_beta_phase`, this audit independently ran twice:

```sh
pdflatex -interaction=nonstopmode -halt-on-error \
  log_tail_logpower_critical_phase_standalone.tex
```

Both passes completed successfully and produced the same three-page PDF.
The final log scan found no undefined references, LaTeX errors, or box
warnings.

## Boundary and disposition

The proof atoms A1--A6 in
`todo/R7_LOGPOWER_CRITICAL_PHASE_BLUEPRINT_20260914.md` are passed for this
literal family.  This audit leaves the source-comparison and priority gates
open.  The result must remain described as `priority_unverified`; it is not a
general regular-variation theorem and must not be represented as first or
submission-ready.
