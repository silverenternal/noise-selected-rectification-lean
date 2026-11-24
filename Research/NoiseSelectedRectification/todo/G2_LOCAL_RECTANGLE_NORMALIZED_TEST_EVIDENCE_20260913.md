# Local rectangle normalized-test evidence

P2LocalRectangleNormalizedTest.exists_actualRectangle_normalized_test_limit derives one positive-radius physical rectangle and a strictly positive scalar inverse coefficient before choosing any continuous test. Its actual weighted likelihood integral divided by its actual unweighted likelihood integral tends to actualWeightedRectangleLimit / actualRectangleLimit on that same region. The two epsilon^normalRank factors and the common positive Haar coordinate factor cancel exactly. No full-posterior denominator is substituted.

The preceding shared physical theorem was strengthened with positivity from the scalar test psi=1 on its own radius, via actualRectangleLimit_pos_of_tendsto. This avoids mixing independent existential rectangles. The statement is a local normalized integral law, not the global posterior law or intrinsic Hausdorff coefficient identification.

Focused check `lake env lean Research/NoiseSelectedRectification/P2LocalRectangleNormalizedTest.lean` succeeded with only propext, Classical.choice, Quot.sound; normal OLean generated. Log: todo/G2_LOCAL_RECTANGLE_NORMALIZED_TEST_CHECK_20260913.log. Final batch build/audit follows registration.
