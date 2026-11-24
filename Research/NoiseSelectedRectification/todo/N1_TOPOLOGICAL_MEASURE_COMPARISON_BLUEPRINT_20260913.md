# N1: local inequalities on neighbourhoods of one fixed domain

For two arbitrary measures μ and ν on a second-countable Borel space, fix
a measurable set S and a factor c in ENNReal. Suppose each point of S has
an open neighbourhood U on whose measurable subcells B ⊆ S ∩ U the
inequality μ(B) ≤ c ν(B) holds. Prove μ(S) ≤ c ν(S).

Choose the neighbourhoods with index type S, handle empty S separately,
extract a countable subcover by hereditary Lindelöf, and intersect with S.
The countable measurable-cover theorem then applies to these actual subcells.
Neither local finiteness nor finite total mass is required.

For factors c_i and d_i tending to one along a nontrivial filter, apply the
comparison in both directions at each parameter, then use closedness of
order and ENNReal multiplication continuity at the nonzero factor one.
This yields equality of the two measures on S even when their value is top.

This gives the topological input to fixed-chart gluing. The two measures
still need to be constructed as actual image-Hausdorff and Jacobian-weighted
measure, and their local inequalities derived, before an area formula follows.
