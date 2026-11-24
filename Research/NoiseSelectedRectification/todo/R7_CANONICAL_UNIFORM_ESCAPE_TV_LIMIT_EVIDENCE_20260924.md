# R7 canonical posterior-to-uniform escape TV limit — stages 03→05 evidence

The focused source proves:

- `tendsto_selectedCriticalRoots_fullEscapeDensity_l1_uniform_zero`;
- `tendsto_selectedCriticalRoots_fullToUniform_physicalDensityTV_zero`;
- `tendsto_selectedCriticalRoots_actualFullToUniformSetwiseTV_zero`.

Validation:

```text
lake env lean \
  Research/NoiseSelectedRectification/R7CanonicalUniformEscapeTVLimit20260924.lean
```

passed.  Every printed theorem depends exactly on `propext`,
`Classical.choice`, and `Quot.sound`.

Stage 03 closes the literal fixed-reference `L¹` limit, stage 04 transports
it through the exact half-`L¹`/event-supremum identity, and stage 05 closes
the canonical successor-indexed claim

```text
sSup (measureEventDiscrepancies
  (escapeProjected A_n
    (Measure.map (r7PhysicalToTaggedMap L_n (1/2))
      (scalarPhysicalPosteriorMeasure L_n (1/2))))
  uniformEscapeTargetMeasure) → 0,
```

where `L_n=((n+1:ℕ):ℝ)` and
`A_n=criticalManuscriptEscapeScale (criticalRootSequence (n+1))`.  This is
the final conventional event-supremum TV limit for the actual canonical
pushed-forward physical posterior.
