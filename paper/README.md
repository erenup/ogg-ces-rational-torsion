# Paper build guide

The final v2.2 manuscript is included as `torsion_modular_jacobians.pdf` with its LaTeX source. Version 2.2 adds Appendix A, “The computation behind Proposition 14.9,” and the reviewed v2.2 package is 76 pages. This directory differs from the reviewed v2.2 package only by the section Statements and Declarations (`sec_declarations.tex`) and its input line before the bibliography; by the author line and the matching `pdfauthor` setting; by the closing paragraph “Note added” of `sec_intro.tex`; and by the corresponding bibliography entry in `sec_bib.tex`. `torsion_modular_jacobians.tex` differs by three lines, and the PDF was rebuilt from this source. The template-compatible aliases `main.pdf` and `main.tex` remain copies of those canonical files. The other source files retain their reviewed names and hashes; the reviewed package contains 18 `.tex` files, and this directory adds `sec_declarations.tex` and the alias `main.tex`.

Build the canonical source in a separate directory so the included PDF is not overwritten:

```text
mkdir -p build
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build torsion_modular_jacobians.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build torsion_modular_jacobians.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build torsion_modular_jacobians.tex
```

The source contains its bibliography in `sec_bib.tex`; BibTeX is not required. A clean build should have zero errors, zero undefined references or citations, and zero overfull boxes. The included PDF has 77 pages.

Template deviation: the reviewed package uses the canonical names `torsion_modular_jacobians.tex` and `torsion_modular_jacobians.pdf`; `main.tex` and `main.pdf` are added as byte-identical compatibility aliases for the house layout.
