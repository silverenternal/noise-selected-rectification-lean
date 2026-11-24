#!/usr/bin/env python3
"""Evaluate the original 5% and 48-to-64 thresholds on this new run.

This numerical gate is not a mathematical proof or an interval-error bound.
"""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
result = json.loads((root / 'results.json').read_text())
rows = []
for profile_name, profile in result['profiles'].items():
    for item in profile['rows']:
        orders = {entry['order']: entry for entry in item['orders']}
        previous, target, finer = (orders[o] for o in (48, 64, 96))
        A, L = item['predicted_A'], profile['L']
        err_second = abs(target['evidence_second_scaled'] - A) / A
        err_posterior = abs(target['rare_posterior_over_eps'] - A / L) / (A / L)
        e48 = abs(target['evidence'] - previous['evidence']) / abs(target['evidence'])
        r48 = abs(target['root_mass'] - previous['root_mass']) / abs(target['root_mass'])
        e96 = abs(finer['evidence'] - target['evidence']) / abs(finer['evidence'])
        r96 = abs(finer['root_mass'] - target['root_mass']) / abs(finer['root_mass'])
        passed = err_second <= .05 and err_posterior <= .05 and e48 <= .01 and r48 <= .01
        rows.append({'profile': profile_name, 'epsilon': item['epsilon'],
                     'order_64_relative_error_second': err_second,
                     'order_64_relative_error_posterior': err_posterior,
                     'relative_change_evidence_48_to_64': e48,
                     'relative_change_root_mass_48_to_64': r48,
                     'relative_change_evidence_64_to_96': e96,
                     'relative_change_root_mass_64_to_96': r96,
                     'pass': passed})
report = {'scope': 'post-hoc exploratory run chosen after original failure; original run acceptance is not changed',
          'thresholds': 'reused numerical thresholds only (not a pre-registered confirmation): both relative deviations <=0.05 and 48-to-64 evidence and root relative changes <=0.01',
          'results': rows, 'all_pass': len(rows) == 4 and all(row['pass'] for row in rows),
          'limitation': 'finite-domain truncation bounds and quadrature-refinement changes are not certified quadrature-error bounds; numerical checks are not a proof'}
(root / 'acceptance.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
if not report['all_pass']:
    raise SystemExit(1)
