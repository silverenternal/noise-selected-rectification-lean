# Post-integration audit: R4 global moving-parameter canonical law

Date: 2026-09-15

Status: **passed for the stated scalar analytic theorem and its current
manuscript integration; `priority_unverified`.**

This is an independent post-integration audit of Theorem
`thm:global-canonical-law` in
`manuscript/r4_coalescing_contact/main.tex`, against
`R4_NONCOMPACT_LAMBDA_RELATIVE_MOMENT_EVIDENCE_20260915.md` and
`R4_NONCOMPACT_LAMBDA_RELATIVE_MOMENT_INDEPENDENT_AUDIT_20260915.md`.
It checks the literal scalar kernel only.  It does not establish a normal-form
extension, a multidimensional theorem, source inclusion or non-inclusion,
priority, novelty, journal fit, or submission readiness.

## Audited theorem

For positive integer `m,n`, `p=m+n`,

```text
h_lambda(y) = exp(-y^(2m) (y-lambda)^(2n) / 2),
H(lambda)   = integral_R h_lambda(y) dy,
delta       = epsilon^(1/p),
```

the integrated theorem assumes a bounded nonnegative prior with `rho(0)>0`
and a **global** alpha-Holder estimate for some `0<alpha<=1`.  It asserts

```text
integral |y|^alpha h_lambda(y) dy
 <= B_(m,n,alpha) (1+|lambda|)^alpha H(lambda),             (MR)
```

followed by relative evidence and total-variation bounds with

```text
theta = A_alpha B_(m,n,alpha)
        delta^alpha (1+|lambda|)^alpha / rho(0).
```

The final path statement is only for `epsilon -> 0`, `tau -> 0`, and
`lambda=tau/delta`.  This matches both predecessor records.  In particular,
the global Holder hypothesis was retained; local continuity and a compact
parameter window were not silently substituted.

## Independent mathematical checks

### Sign and root-zero lower bound

The reflection identity

```text
h_(-L)(-y)=h_L(y)
```

is exact, so it preserves both `H` and the alpha-moment without swapping
`m,n`.  For `L>=2`, on `y=L^(-n/m)u`, `|u|<=1`, one has `|y|<=1` and
`|y-L|<=L+1<=3L/2`.  Thus

```text
y^(2m)|y-L|^(2n) <= (3/2)^(2n),
H(L) >= 2 exp(-(3/2)^(2n)/2) L^(-n/m).
```

This is exactly equation (9) of the integrated proof.  The lower-bound
power is correctly associated with the root at zero; no unproved symmetric
replacement is used.

### Inner region and both tails

On `|y|<=2L`, the moment is at most `(2L)^alpha H(L)`.  On `y>2L`,
`|y-L|>=|y|/2`; on `y<-2L`, `|y-L|>=|y|`.  Hence on both tails

```text
h_L(y) <= exp(-2^(-2n-1)|y|^(2p)).
```

Writing `c=2^(-2n-1)` and
`K=sup_(r>=0) r^alpha exp(-c r^(2p)/2)<infinity`, their combined alpha
moment is bounded by a constant times `exp(-cL)`.  Dividing by the displayed
root-zero lower bound yields a constant times
`L^(n/m) exp(-cL)`, which is bounded by a constant times `L^alpha` for
`L>=2`.  Together with the inner region this proves (MR).  The compressed
sentence at manuscript lines 399--400 is therefore justified by the full
calculation in the two evidence records.

### Relative normalization and TV factor

With `F=rho(delta .)h_lambda`, `G=rho(0)h_lambda`,
`A=integral F`, and `C=integral G=rho(0)H(lambda)`, global Holder continuity
and (MR) give `D=||F-G||_1 <= theta C`.  Thus

```text
|A/C-1| <= theta,
A >= (1-theta)C.
```

The denominator is the actual normalizer `A`.  Since
`||F/A-G/C||_1<=2D/A` and `d_TV=||.||_1/2`, the integrated inequality

```text
d_TV(F/A,G/C) <= theta/(1-theta)
```

has the correct factor and requires `theta<1` exactly as stated.

### Coalescing scope and fixed-separation boundary

For `lambda=tau/delta`,

```text
delta^alpha (1+|lambda|)^alpha = (delta+|tau|)^alpha.
```

It tends to zero precisely along the stated coalescing paths.  The integrated
remark correctly excludes removal of `tau->0`: for `m=n=1`, a nonconstant
bounded Lipschitz prior and fixed `tau!=0` produces different actual contact
weights `rho(0)` and `rho(tau)`, while the canonical law uses `rho(0)` at
both contacts.  The total-variation conclusion therefore need not hold.

## Integration and build checks

The theorem is present as `thm:global-canonical-law` at manuscript lines
349--421, after the compact, fused, and separated regimes.  Its notation
uses the already-defined `P_(epsilon,lambda)`, `Pi_lambda`, `h_lambda`, and
`H(lambda)`, and it adds no external citation or bibliography key.  A fresh
two-pass command

```text
cd manuscript/r4_coalescing_contact
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

completed successfully on 2026-09-15.  The final current-source replay
produced a seven-page A4 PDF.  The current
log has no undefined-reference or undefined-citation warning, and extracted
PDF text contains both the global theorem and its necessary-coalescence
remark.

The first audit pass found that the scope paragraph still described only three
companion notes, omitting the global relative-moment record and this audit.
That traceability omission was repaired in the current source at lines
433--437: it now lists the global moving-parameter law and points to its
dedicated September 15 evidence and post-integration records through the
project reproducibility ledger.  An initial version of the repair printed the
two long filenames directly and caused overfull boxes; current short prose
removes those boxes.  A fresh two-pass build after this repair has no
overfull/underfull, undefined-reference, or undefined-citation diagnostic.

## Disposition

The literal scalar global canonical-law theorem and its current manuscript
integration are supported by the checked proof and its two prerequisite
records.  Keep its stated scope: globally Holder priors and coalescing
`tau->0` paths only.  R4 remains `priority_unverified`.
