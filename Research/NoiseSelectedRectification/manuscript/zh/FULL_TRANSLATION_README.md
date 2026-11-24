# Full Chinese reading mirror

`main_full.tex` and `main_full.pdf` mirror the current QTDS-facing
`../en/main.tex`. The older `main.tex` and `main.pdf` in this directory are
historical, incomplete Chinese drafts and should not be used to check the
current English submission manuscript.

The mirror was generated with `build_full_translation.py` using a local
translation model. All displayed formulas, theorem/proof environments,
labels, references, and citations are retained from the English source;
the Chinese figure is `../figures/fibre_selection_zh.pdf`. The English
source remains authoritative for mathematical wording. The Chinese prose
is a reading aid and has not had a line-by-line human translation audit.

Rebuild from this directory:

```sh
python3 build_full_translation.py
xelatex -interaction=nonstopmode -halt-on-error main_full.tex
xelatex -interaction=nonstopmode -halt-on-error main_full.tex
```

The builder requires the locally installed `qwen3.5:4b` Ollama model and
an Ollama server at `127.0.0.1:11434`. Its translation cache is local
to this directory; no unpublished manuscript text is sent to a
third-party translation service by the builder.
