# R7 raw joint to manuscript `q_L` semantic audit

## Checked conventions

- `R7ScalarPhysicalPosteriorObjects20260923` defines the raw physical law on
  `(x,y)` against `volume.prod volume`, with likelihood scale `exp(-L)`.
- `R7TargetBindDensityBridge20260923.r7TargetJointSquareDensity` is the
  square-coordinate target density, with square variable `t=x^2` and the
  project target/reference measures; its finite branch modules retain both
  signs rather than silently replacing the square map by an injective map.
- Active `manuscript/r2_beta_phase/log_tail_section.tex` gives equation (1)
  for `K_L`, equation (13) after the `u` coordinate transformation, and (17)
  for `q_L(r)` with `r>0`, using the extra rescaling `A_L` and normalizer
  `K_L`.

## Result

The registered raw joint chain is internally consistent through its physical
normalizer, sign-tag/square reference, and escape-density representations.
No theorem found identifies its full-D raw joint marginal, after the
manuscript `u/A_L` rescaling, with equation-(17) `q_L`.  This is not a detected
sign contradiction; it is a missing named transport: (i) exact `t -> u -> r`
map including `A_L`; (ii) pushed reference/Jacobian including both signs; and
(iii) equality of the resulting density to the TeX `h(Ar)D(g(Ar)-g(A))/K_L`.

The next exact Lean premise is a same-reference pushforward density identity
for the full D normal marginal under that explicit manuscript rescaling.
It must consume the existing scalar normalizer identity and the registered
`L=log(1/epsilon)` scalar conversion, but cannot be inferred from either.
