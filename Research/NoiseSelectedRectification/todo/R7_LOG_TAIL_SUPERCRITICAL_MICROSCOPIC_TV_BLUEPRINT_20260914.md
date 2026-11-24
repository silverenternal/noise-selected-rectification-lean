# R7 supercritical microscopic normal-law blueprint

Status: **completed conventional-proof atom for the exact family; independent
adversarial review and source/priority gates remain open.**

## Target

For the exact R7 family

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
```

with independent standard Gaussian `X,Y`, fix `alpha>1/2`. Under the
likelihood-tilted law `P_(alpha,epsilon)`, define the microscopic normal
coordinate

```text
W_epsilon = F_alpha(X,Y)/epsilon.
```

The target is total-variation convergence of `(X,W_epsilon)` to the product
of the already identified `X` limit and a standard normal law. This is not a
claim about the unscaled pair `(X,Y)`: on every fixed `x`, that `Y` coordinate
collapses at the scale `epsilon/a_alpha(x)`, while this atom retains that
scale explicitly.

## Atomic route

| atom | argument | disposition |
|---|---|---|
| A1 | `a_alpha(x)>0`, so `(x,y) -> (x,w=a_alpha(x)y/epsilon)` is a measurable bijection with one-dimensional Jacobian `epsilon/a_alpha(x)` on each `x` fibre | passed by direct formula |
| A2 | cancel the Gaussian `x` density against `1/a_alpha(x)` and identify the joint density as a product limiting density times a factor in `[0,1]` | passed by equation (1) in the proof record |
| A3 | apply bounded convergence to the factor under the limiting product probability law | passed by equation (2) |
| A4 | normalize the exact density and apply Scheffe's lemma on `R^2` | passed by equations (3)--(4) |
| A5 | distinguish the conclusion from an unscaled joint posterior law and from a finite-tail/general-tail extension | scope boundary recorded |

The full conventional derivation is in
`R7_LOG_TAIL_SUPERCRITICAL_MICROSCOPIC_TV_20260914.md`, with a standalone
manuscript fragment in
`manuscript/r2_beta_phase/log_tail_supercritical_microscopic_extension.tex`.

## Required remaining gates

1. An independent adversarial audit must rederive the change of variables,
   the two `sqrt(2*pi)` factors, and the probability normalization.
2. A direct primary-source comparison must determine whether this particular
   rescaled joint-TV statement is already covered. Until then it carries no
   originality, priority, or submission claim.
3. Integrating this fragment into the active R7 manuscript requires its
   separate editorial and source gates; this blueprint itself does not alter
   manuscript scope.
