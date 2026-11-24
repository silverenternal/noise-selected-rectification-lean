# Evidence: selected-subset integrability inheritance

Implementation:

`Research/NoiseSelectedRectification/N1AffineSelectedSubsetIntegrabilityInheritance20260924.lean`

Endpoints:

1. physical Gaussian-likelihood `IntegrableOn` inheritance;
2. live coordinate-derivative `IntegrableOn` inheritance;
3. combined packaging of both exact frozen-Haar COV integrability premises.
4. derivative-coordinate child-to-parent set inclusion;
5. exact derivative-coordinate intersection identity;
6. measurable-child coordinate-cell inheritance.

The shared file already contained endpoints 1--3 from a concurrent agent.
They were preserved.  The combined theorem's two calls were changed to fully
qualified names in the current namespace, and endpoints 4--6 were appended
as the middleware required by the subset COV producer.

Root focused Lean replay of the merged module passed for all five printed
endpoints.  Their axiom dependencies were exactly:

```text
propext
Classical.choice
Quot.sound
```

No `sorry`, `axiom`, or `admit` is present.  Registration and full
trusted-boundary replay remain pending.  This agent did not start a Lean
process during the merge or this status update.
## Registered aggregate replay

The merged inheritance module is registered and passed the 10,012-job replay.
Status: `passed_scoped; registered`.
