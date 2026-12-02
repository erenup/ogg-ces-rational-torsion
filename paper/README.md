# Paper

This folder contains the manuscript “Rational torsion of modular Jacobians”.

- `main.tex`: the main LaTeX file. It inputs the section files `sec_*.tex`, `sec2_*.tex` and `sec3_*.tex`; `sec_mixed.tex` inputs `frag_small.tex`. The bibliography is in `sec_bib.tex`.
- `main.pdf`: the compiled manuscript (151 pages).
- `LICENSE`: the CC BY-SA 4.0 license of the files in this folder.
- `SHA256SUMS`: the SHA-256 manifest of the files in this folder.

The programs, data files and recorded outputs named in the paper are in `verification/j1n/`: the data file and checkers of the appendix (`cuspidal_N200.tsv`, `check_cuspidal_table.py`, `check_index_matrices.py`), the directory `level195/`, and the directories `rule/`, `presentation/`, `relations/`, `excess/`, `fixed_classes/` and `seventeen_pairs/` named in Parts II and III.

## Build

Build in a separate directory so the included PDF is not overwritten. Run `pdflatex` three times:

```text
mkdir -p build
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex
```

BibTeX is not required. A clean build has zero errors, zero undefined references or citations, and zero overfull boxes; `build/main.pdf` has 151 pages.
