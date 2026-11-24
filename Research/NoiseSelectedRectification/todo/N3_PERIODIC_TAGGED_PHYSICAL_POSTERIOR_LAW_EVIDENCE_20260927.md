# Physical posterior law represented by the original tagged image

`N3PeriodicTaggedPhysicalPosteriorLaw20260927.lean` works under the displayed original canonical `hnonescape` and nonempty-fibre premises. Its branchwise weighted COV theorem equates the two tagged coordinate-image numerator integrals with the same observable's integral over their represented **physical pair-space region**. It then defines the actual physical law by normalizing the genuine full posterior restricted to that region; the coordinate-space tagged image itself is not silently treated as a physical posterior.

The represented region has true full-posterior mass tending to one, and its normalized restriction is eventually a probability measure. For every unit bounded-Lipschitz test, the physical integral differs from the full posterior by at most twice the omitted physical posterior mass. It follows that this conditioned physical law has the existing named ambient bounded-Lipschitz limit; the file also proves convergence for every bounded continuous physical test. These are conditional original selected/tagged results; they do not prove canonical `hnonescape` or ambient total-variation convergence to the singular sheet law.

Focused Lean compilation passed; five printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`.
