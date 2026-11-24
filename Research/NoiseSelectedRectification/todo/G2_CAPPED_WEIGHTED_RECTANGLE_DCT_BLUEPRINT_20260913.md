# Weighted DCT radius under a prescribed positive cap

Refactor the existing proof into `exists_actualRectangle_fullNormal_tangent_weighted_limit_le`. Accept any `cap > 0`; choose `r = min (r0/2) cap` before introducing the continuous test function. Positivity follows from positivity of both minimum arguments. Both coordinate distances are at most r and hence at most r0/2, so the existing owned coordinate ball supplies all geometric, residual, and multiplier certificates on this smaller rectangle. The same generic DCT then applies to every continuous test on that shared radius.

Return `r > 0`, `r <= cap`, the exact existing chart-target/agreement/C1 certificate, and all continuous-test limits. Preserve the old endpoint and its signature as the cap=1 wrapper, without duplicating the analytic proof. This allows independently derived Gaussian and area radii to be supplied as a cap before choosing the DCT rectangle.
