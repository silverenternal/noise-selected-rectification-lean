# G1 Barbe artifact replay audit (2026-09-13)

The existing Barbe statement audit records source archive hash
`99f6392ab2413...` and theorem locations (`ch5.tex`, Theorem 5.1 and
Corollary 5.3).  A fresh replay was attempted from the project environment:

```text
curl -L --fail --connect-timeout 5 --max-time 15 \
  https://export.arxiv.org/src/math/0312132 -o /tmp/barbe_src.tar.gz
```

The request failed with curl error 35 (connection reset), so the historical
hash could not be recomputed in this session.  No local Barbe source archive
is present under `output/`; therefore this audit does not promote the row to a
newly reproduced primary artifact.  The theorem-level claims remain those
already recorded in `todo/G1_BARBE_SOURCE_AUDIT_20260912.md` and the prior-art
matrix, with their scope limited to the cited theorem statements.

This replay failure is an external availability issue, not evidence that the
Barbe theorem is false.  It does not alter G1-1/G1-2 status or any novelty
claim; the source audit remains a bounded comparator record.
