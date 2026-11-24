"""Reproducible arithmetic diagnostics, not substitutes for analytic proofs."""

import json
import math
from pathlib import Path


def scale(n):
    return 4 ** (n + 1)


def logaddexp(a, b):
    top = max(a, b)
    return top + math.log1p(math.exp(min(a, b) - top))


rows = []
for n in range(9):
    s = scale(n)
    assert s >= 4 * (n + 1)
    assert all(scale(k) * 4 <= s for k in range(n))
    assert all(scale(n + 1 + k) >= 4 * s + 4 * k for k in range(9))
    assert -s / 2 - s / 4 == -3 * s / 4
    error_log = logaddexp(math.log(3) - s / 4, math.log(2) - 5 * s / 4)
    row = {
        "n": n,
        "s": s,
        "log_residual_level": -s,
        "log_fixed_prior_spike_weight": -s / 2,
        "log_noise": math.log(2) / 2 - s - math.log(s) / 2,
        "log_selected_mass": -3 * s / 4,
        "residual_over_noise": math.sqrt(s / 2),
        "log_competing_over_selected_upper": error_log,
        "posterior_lower_formula": "1 / (1 + exp(log_competing_over_selected_upper))",
    }
    if error_log > -30:
        row["posterior_lower_float_approx"] = 1 / (1 + math.exp(error_log))
    rows.append(row)

result = {
    "scope": "Fixed prior proportional to uniform[0,1] + sum b_n dirac(a_n); fixed residual identity.",
    "warning": "Finite arithmetic checks do not prove measure inequalities or asymptotics. Logarithmic output avoids displaying rounded values as exact posterior mass one.",
    "rows": rows,
}
Path(__file__).with_name("sequence_check.json").write_text(json.dumps(result, indent=2) + "\n")
print("Checked 9 scales, 36 previous-level inequalities and 81 future-level inequalities.")
for row in rows[:4]:
    print(row)
