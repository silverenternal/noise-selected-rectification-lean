# R2 finite-tail critical TV adversarial audit

Status: **passed as an independently checked finite-tail proof atom.** This
audit checks the critical proof in
`R2_FINITE_TAIL_CRITICAL_TV_REPAIR_20260914.md` from the exact Gaussian
product density. It establishes neither a general noncompact theorem, a joint
`(X,Y)` law, priority, novelty, nor submission readiness.

## Claim audited

For Borel locally bounded `q` with finite one-sided limits `q_-` and `q_+`,
put

```text
a(x) = exp(-x^2/2+q(x)),  epsilon=exp(-L),
S = exp(-q_-)+exp(-q_+).
```

The tilted law of `X/sqrt(2L)` converges in TV to the density

```text
exp(-q_-)/S on (-1,0),
exp(-q_+)/S on (0,1),
0 elsewhere.
```

## Adversarial checks

1. **Global bound.** The two tail limits and local boundedness yield one
   finite `M` with `abs q(x) <= M` on the whole line; no continuity of `q` is
   needed.
2. **Scaled density.** For `z=x/sqrt(2L)`, direct algebra gives

   ```text
   r_L(z) = (epsilon sqrt(L)/Z_L) s_L(z),
   s_L(z) = 1/sqrt(pi) /
     sqrt(exp(-2L(1-z^2))+exp(2q(sqrt(2L)z))).
   ```

   The Jacobian and Gaussian factor agree exactly, so the same identity gives
   both the normalized density and its normalizer.
3. **Central and transition strips.** From the global bound,
   `s_L <= exp(M)/sqrt(pi)` everywhere. The central interval and two
   transition strips therefore have mass bounded by constants times `eta`.
   This controls the two locations at which a nonuniform tail limit of `q`
   might otherwise be used incorrectly.
4. **Bulk and outer tails.** On `eta <= abs z <= 1-eta`, one-sided tail
   convergence is uniform and gives the two limiting constants. On
   `abs z > 1+eta`, the first denominator term gives
   `s_L(z) <= exp(-L(z^2-1))/sqrt(pi)`. Summing both tails yields the stated
   `exp(-2L eta)/(sqrt(pi)L)` bound; the factor two is accounted for.
5. **Normalizer and TV.** The four-region split proves
   `Z_L/(epsilon sqrt(L)) -> S/sqrt(pi)`. At every `z` outside
   `{-1,0,1}`, the scaled densities converge to the displayed limit. Both
   prelimit and limit functions have mass one, so Scheffe's lemma applies on
   Lebesgue measure and gives TV convergence.

## Disposition

No missing Jacobian, factor-two, transition mass, tail, or topology error was
found. The finite-tail critical TV atom is `passed` under its exact
assumptions. This status does not extend to tails without finite one-sided
limits and does not supply a literature-priority conclusion.
