# Higher-rank actual cell vanishing blueprint

From `exists_positiveRadius_actualCellMass_le_noise_pow_rank`, extract an
actual positive-radius inverse cell with mass bounded by `K epsilon^r`,
where `r=rank DF(x)`. For a natural q<r, positivity of the actual likelihood
gives

`0 ≤ cellMass(epsilon)/epsilon^q ≤ K epsilon^(r-q)`

at positive noise. The positive integer power r-q tends to zero, giving the
rescaled mass limit by squeeze. Only F-side clean/ownership certificates,
Gaussian-prior compatibility, stratum membership and q<r are inputs; no
chart, cell budget or posterior limiting hypothesis is introduced.

This is unnormalized likelihood mass on a single actual derived cell. It
does not prove normalized posterior suppression, since that additionally
requires a denominator lower bound of order epsilon^q. No countable sum or
uniform cross-cell tail is inferred.
