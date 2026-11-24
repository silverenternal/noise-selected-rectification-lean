# R1 fixed-prior sharpness: bounded node evidence

The construction and analytic estimates in
`R1_FIXED_PRIOR_RESIDUAL_SPIKES_BLUEPRINT_20260913.md` identify a fixed
probability prior and fixed residual for which a polynomial evidence lower
bound does not force residual `O_P(epsilon)`. This delivery contains a
complete explicit analytic route, reproducible arithmetic diagnostics and
kernel-checked substantive atoms. It is **not yet a kernel-checked full
posterior counterexample**.

## Fixed objects, not noise-dependent counterexamples

The Lean definitions use

```text
s_n=4^(n+1), a_n=exp(-s_n), b_n=exp(-s_n/2),
priorNumerator=volume.restrict[0,1] + sum_n ofReal(b_n) • dirac(a_n),
fixedPrior=normalize(priorNumerator), residual(x)=x,
epsilon_n=sqrt(2)*a_n/sqrt(s_n).
```

`fixedPrior` has type `ProbabilityMeasure ℝ` and no noise parameter. Its
finite numerator is nonzero, so normalization does not use the zero-measure
fallback. The whole infinite collection of atoms is fixed before the noise
sequence is chosen. The residual is the identity for every noise value.

## Kernel-checked results

`R1FixedPriorSpikeSequences.lean` proves:

- `summable_spikeWeight`, `priorNumerator_univ`, numerator finiteness and
  nonzeroness, and `fixedPrior_isProbability`;
- `baseline_evidence_lower` by integrating the actual likelihood on
  `[0,epsilon]`, followed by `exists_fixedPrior_evidence_floor`:
  a derived c>0 satisfies
  `c*epsilon <= integral likelihood_epsilon d fixedPrior` for every
  `0<epsilon<=1`. This is a real measure integral, not an assumed floor;
- `selected_atom_likelihood_mass`: the selected raw atom's prior weight
  times its actual likelihood is exactly `exp(-3s_n/4)`;
- positive `noiseLevel`, `noiseLevel<=residualLevel`, and
  `tendsto_noiseLevel_zero`;
- `residual_over_noise` and `tendsto_residual_over_noise_atTop`:
  the selected residual divided by noise equals `sqrt(s_n)/sqrt(2)` and
  tends to infinity;
- the exact scalar competing-mass expression divided by selected mass is
  `3exp(-s_n/4)+2exp(-5s_n/4)` and tends to zero.

The last scalar theorem explicitly does not assert a measure comparison.
It cannot by itself establish posterior domination.

## Remaining exact formalization edge

To turn the analytic blueprint into a Lean posterior counterexample, prove
these additional statements for the existing fixed definitions:

1. the `a_n` are pairwise distinct and the continuous baseline gives zero
   mass to each singleton;
2. the baseline likelihood integral at epsilon_n is at most `2exp(-s_n)`;
3. the sum over k<n is at most `exp(-s_n)` using `s_k<=s_n/4` and the total
   fixed atom mass bound B<1;
4. the remaining atom prior mass is at most `2exp(-2s_n)`, hence so is its
   likelihood mass;
5. nonnegative integration and normalization give the actual posterior
   singleton ratio, which is then squeezed to one by the already checked
   scalar error limit. For every fixed M>0, the checked diverging ratio
   places that singleton in `{x: |residual x|>=M epsilon_n}` eventually.

The blueprint supplies the exact inequalities and constants for these
steps. No unproved one is currently a Lean axiom or theorem premise.

## Numerical/symbolic diagnostics

`output/residual_rate_sharpness_20260913/check_sequences.py` checks nine
scales, 36 exact integer previous-level inequalities, 81 future-level
inequalities and the selected-mass exponent identity. It writes
`sequence_check.json` using logarithmic errors to avoid interpreting
floating-point underflow as an exact zero or rounded mass as exactly one.

The analytic lower-bound expression for selected posterior mass is about
0.947915 at n=1 and 0.9999996624 at n=2. At n=3 its relative competing-mass
upper bound has log about -62.9014. These finite arithmetic evaluations are
not proofs of the measure inequalities or asymptotic statements.

## Validation and interpretation

Focused command from repository root:

```text
lake env lean Research/NoiseSelectedRectification/R1FixedPriorSpikeSequences.lean \
  -o .lake/build/lib/lean/Research/NoiseSelectedRectification/R1FixedPriorSpikeSequences.olean
```

Exit 0, no warnings. The final log
`R1_FIXED_PRIOR_RESIDUAL_SPIKES_CHECK_20260913.log` prints exactly
`propext`, `Classical.choice`, `Quot.sound` for all seven selected statements.
The arithmetic script exits 0. No integration or main TODO table was edited.

This is a compactly supported **atomic** prior. It does not satisfy the
project's Gaussian prior compatibility, although the residual itself is
smooth and regular. It therefore cannot disprove an O(epsilon) result for
the full smooth Gaussian-compatible NSR-S class. Nor does this node prove
logarithmic optimality, a new mathematical first-discovery claim, or spatial
posterior non-tightness. Its potential theoretical role is to distinguish
what follows from a probability prior and polynomial evidence floor alone
from what requires additional prior/geometric control.
