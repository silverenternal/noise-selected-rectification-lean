# Independent referee review: R2 beta-phase evidence

Review date: 2026-09-14. Status: **historical pre-repair review; subsequent
repair dispositions are recorded below.**

Scope: an independent mathematical reading of
`R2_NONCOMPACT_BETA_PHASE_EVIDENCE_20260914.md` (literal model),
`R2_NONCOMPACT_PHASE_ROBUST_EXTENSION_20260914.md` (finite tail limits), and
`R2_BETA_LOG_TAIL_CRITICAL_PHASE_20260914.md` (logarithmic-tail family).
This review makes no priority, originality, or publication conclusion. It
does not upgrade any proof status. `TV` uses the source convention: one half
of the density `L1` distance.

## Verdict

I found no algebraic counterexample to the stated evidence constants or
limiting densities. Direct changes of variables recover the main factors:

* literal supercritical: `t=x^2=L/beta+u` gives the prefactor
  `sqrt(beta/(2*pi))`, then the beta integral gives
  `B((2*beta-1)/(4*beta),1/(4*beta))/(2*sqrt(2*pi*beta))`;
* finite-tail supercritical: retaining each half-line gives
  `sqrt(beta)/(2*sqrt(2*pi))` times the sum of the two `w_(beta,q_s)`
  integrals; and
* logarithmic tails: `t=x^2` gives `Z=epsilon*K_L/sqrt(2*pi)`, and the
  signed square-root pushforward of `Beta(kappa,1)` has density
  `kappa*|y|^(-2*alpha)*1_{|y|<1}`.

The finite-tail and logarithmic-tail notes are not yet referee-complete
analysis proofs. Two arguments need quantitative completion and three
phrases need narrowing. None of these findings proves a displayed theorem
false.

## Material proof omissions

### R2-Beta-Review-1: critical finite-tail TV law omits its transformed density

**Severity: material proof omission; theorem plausible.**

Lines 112--130 of the finite-tail note say that an "identical argument"
proves the TV result. Evidence convergence alone is insufficient: before
Scheffe, the proof must display the density after `x=sqrt(2*L)*z`. At
`beta=1/2`, it is

```text
r_L(z) = sqrt(2*L) phi(sqrt(2*L)*z)
         [1+exp(2*L-(2*L)*z^2+2*q(sqrt(2*L)*z))]^(-1/2)
         / Z(epsilon).
```

The proof must establish its a.e. limit separately on `(-1,0)` and `(0,1)`,
use the evidence asymptotic for its normalizer, and then invoke Scheffe.
This is repairable under (H): tail convergence is uniform away from zero in
the scaled coordinate, while the transition and outer pieces control the
remaining mass. As written the TV result is only a proof sketch.

### R2-Beta-Review-2: log-tail cutoff arguments conflate fixed and relative strips

**Severity: material proof omission; constants and limits appear repairable.**

For `alpha<1/2`, lines 162--178 call the middle range an "`O(1)` transition
strip" after splitting at `(1-delta)T_L` and `(1+delta)T_L`. That relative
strip has length `2*delta*T_L`, not `O(1)`, and can contribute order
`delta*T_L^kappa`. A complete proof must first fix `delta`, bound the upper
tail using monotonicity of `S_L`, compute the regular-variation integral
below `(1-delta)T_L`, bound the normalized relative strip by
`C_alpha*delta` (or its explicit limiting integral), then send `L` to
infinity and `delta` to zero. The same normalized-density estimates are
needed for the later Scheffe step; pointwise convergence for `v != 1` alone
does not supply them.

For `alpha=1/2`, lines 180--203 similarly say the transition layer is
`O(1)` without declaring it in `t` or in `r`. A fixed-width `t` layer near
`T_L` is harmless; a fixed-width `r` layer is not. State the pushforward
density under `r=log(1+t)/log(1+T_L)`, control a fixed-width `t` layer, and
then prove the `r<1` and `r>1` pieces. Until this is done, (7), (8), and (15)
are credible asymptotics but incomplete referee-level proofs.

## Statement and wording repairs

### R2-Beta-Review-3: ``necessary'' is stronger than the evidence

**Severity: overstatement.**

The finite-tail note, lines 162--185, proves that `q=o(x^2)` does not force
the literal critical scale. It does not prove finite tail limits (H) are
necessary for the theorem or conclusion. Replace the final sentence with:
"Some condition stronger than `q=o(x^2)` is needed for this particular
finite-tail conclusion; (H) is one sufficient condition."

### R2-Beta-Review-4: ``complete classification'' must remain family-specific

**Severity: wording overreach.**

The log-tail title/status calls this a "complete alpha classification." Its
scope boundary correctly restricts it to
`a_alpha(x)=exp(-x^2/2)(1+x^2)^alpha`. A paper-facing title should say
"classification within the exact logarithmic-tail family". It does not
classify all `q(x) ~ alpha*log(1+x^2)`, much less arbitrary fibres.

### R2-Beta-Review-5: proof-status label should reflect the omissions

**Severity: audit-status issue.**

The literal note supplies an explicit three-piece scalar calculation and
withstands this check. The finite-tail and log-tail notes contain the gaps
above. Until they are repaired, their status should be "claimed with proof
sketch pending independent completion," rather than "proved at the
analysis-proof level." This is not a claim that their limits fail.

## Checks that passed

* The literal critical factor `2/sqrt(pi)` has the correct scaled interval
  length and Jacobian.
* The literal moving-endpoint estimate at lines 115--123 is loose but valid:
  its displayed `exp(-c*L/(2*beta))` bound absorbs the endpoint integral.
* The finite-tail supercritical factor one half is required because its
  `I_(beta;q_-,q_+)` already sums both signs.
* The alpha-log formulas reproduce the literal `alpha=0` evidence and the
  uniform `[-1,1]` law.
* Scheffe is legitimate once each transformed prelimit density is explicitly
  normalized and a.e. convergence has been proved. No factor-two TV error
  was found.

## Required follow-up gate

Do not use the finite-tail or log-tail TV laws, nor describe their proofs as
complete, until Review-1 and Review-2 have displayed pushforward densities
and quantitative transition/tail estimates. The literal model remains a
separately checked scalar result subject to its existing scope and
primary-source gates.

## Post-review disposition (2026-09-14)

Review-1 is resolved and independently audited by
`R2_FINITE_TAIL_CRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md` for the finite-tail
**critical** law. Review-2 is resolved by
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md` for the exact logarithmic-tail
family. The historical findings above remain the reasons those repair files
were required. The later finite-tail supercritical proof is independently
audited in `R2_FINITE_TAIL_SUPERCRITICAL_TV_ADVERSARIAL_AUDIT_20260914.md` and
is passed at its stated scope.

The historical "complete alpha classification" wording has been removed from
the candidate record. Paper-facing wording must stay confined to the exact
`a_alpha(x)=exp(-x^2/2)(1+x^2)^alpha` family; it does not classify all
similar tails or arbitrary fibres.
