# Clean source-build audit

## Source revision — 2 December 2026

The [current build](publication/2026-12-02/README.md) includes both PDFs, their matching TeX sources and SHA-256 manifest.

## Source revision — 1 December 2026

The current manuscript and supplement were rebuilt after the independent
finite-case repairs. Their reviewed files are in
[publication/2026-12-01/](publication/2026-12-01/README.md), with the existing
manuscript titles and standard filenames preserved.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `erdos506_preprint.pdf` | 13 | 402,276 | `8ef94d90c387f2317afa5cd8f958a0371081e6ca828a0282cff3f9fe60375c7d` |
| `erdos506_computational_supplement.pdf` | 11 | 289,794 | `3846d68d821993f150e02931ece4f0f28c68e48d6fa5e4fbf9362574fe69a31a` |

Both documents completed three passes with exit code zero using pdfTeX 1.40.26
(TeX Live 2025/dev/Debian). All 24 pages were rendered and visually checked;
the final changed pages were checked again. No clipping, overlapping text,
overfull boxes, undefined references or LaTeX errors were observed. The main
document retains 17 mathematical-bookmark notices and two underfull bibliography
warnings; the supplement has no warnings.

The source, format, engine, PDF and rendered-page hashes, final build commands
and logs are preserved in the [dated audit](verification/audit/2026-12-01/README.md).
The deterministic current source ZIPs have new checksums, listed beside these
files. The public `v1.0.3` source ZIPs were separately reconstructed from commit
`ca4b7c301ff0c5daa46d18bb07afc858c3fad533` and matched their historical checksums.

## Frozen release build — 30 November 2026

The corrected manuscript and computational supplement were rebuilt on 30 November 2026, after the archive checksum was frozen. Existing titles and filenames are unchanged.

| Asset | Pages | Bytes | SHA-256 |
|---|---:|---:|---|
| `erdos506_preprint.pdf` | 10 | 386,052 | `0f9cdcccb58c6e74e78b4a53baa172d02f93f1ab95b9b4d8586988fda194303e` |
| `erdos506_computational_supplement.pdf` | 10 | 285,004 | `9513408a5004b9e089a6932b8472f3208962853c6c85ea63ddea4564378c8738` |

Engine: pdfTeX 1.40.26, TeX Live 2025/dev/Debian. Each document completed three passes with exit code 0. The local environment needed an explicit TeX input/font search path and a locally generated format because its installed source files lacked a search index; no manuscript change or network download was used to work around that environment issue.

All 20 pages were rendered and visually reviewed. After the final source/checksum changes, the changed pages were rendered and checked again. No clipped or overlapping text, missing glyphs, overfull boxes, undefined references, or LaTeX errors remain. The main document retains 17 harmless hyperref notices about mathematical PDF bookmarks and two cosmetic underfull warnings in the long formal-source bibliography entry. The supplement has no warnings in its final console log.

Both PDFs contain the final archive SHA-256 `851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd`. Engine, format, source, PDF, and rendered-page hashes are recorded in [`verification/audit/pdf/final_pdf_qa.json`](verification/audit/pdf/final_pdf_qa.json), alongside the final build logs.

The reviewed PDF bytes are committed under `publication/v1.0.3/` and uploaded unchanged by the release workflow. Source archives are deterministically generated from the committed files with `tools/make_deterministic_zip.py`; their exact hashes are in `ASSET_SHA256SUMS.txt`. A different TeX installation may produce different PDF bytes, so the source reconstruction and the identity of the reviewed PDFs are separate checks.

Standard source build commands, run repeatedly until references are stable:

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error supplement.tex
```
