# Evidence: compact correction mass sandwich

Implementation:

`Research/NoiseSelectedRectification/N1AffineCompactCorrectionMassSandwich20260924.lean`

Endpoints:

1. compact nonempty closed physical hull;
2. inclusion of the exact aligned open cell in that hull;
3. positive lower and finite upper correction constants;
4. two-sided weighted local-mass inequality.

No `sorry`, `axiom`, or `admit` is present. Root's serialized focused replay
passed for the module. The three printed endpoints use only:

```text
propext
Classical.choice
Quot.sound
```

Status: `passed_scoped; registered`.  The post-registration
`FlowAArchitectureProofs` build completed with 10,016 jobs.  The trusted
source check and transitive trusted-boundary replay passed and checked 16,521
VPSP declarations, using only the same three standard foundations.
