<a name="paper-files"></a>

# Manuscript sources

The preprint is built from [main.tex](main.tex) and the [section files](main-sections/). The computational supplement is built from [supplement.tex](supplement.tex). Bibliographic metadata is in [references.bib](references.bib). [PDFs and matching source archives](../publication/2026-12-02/README.md)

## Reproducing source ZIPs

Run from the repository root. The two archives can be compared byte for byte with the 2 December edition.

```bash
source_dir=$(mktemp -d)
python3 tools/make_deterministic_zip.py --base paper \
  --output "$source_dir/arxiv-source.zip" \
  paper/main.tex paper/main-sections paper/references.bib
python3 tools/make_deterministic_zip.py --base paper \
  --output "$source_dir/supplement-source.zip" paper/supplement.tex
cmp "$source_dir/arxiv-source.zip" publication/2026-12-02/arxiv-source.zip
cmp "$source_dir/supplement-source.zip" publication/2026-12-02/supplement-source.zip
```

To typeset either document, run `pdflatex` on its main file from this directory until cross-references have settled. PDF bytes can depend on the TeX installation. The published PDF hashes identify the distributed copies. [Edition checksums](../publication/2026-12-02/SHA256SUMS.txt) · [Earlier builds](../history/README.md)
