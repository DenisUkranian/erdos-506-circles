# Paper files

The manuscript title and existing source paths are unchanged:

- `main.tex`, with sections in `main-sections/`;
- `supplement.tex`, the computational supplement and verification manual;
- `references.bib`, machine-readable bibliography metadata.

The corrected [v1.0.3 release](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3) keeps the asset names `erdos506_preprint.pdf`, `erdos506_computational_supplement.pdf`, `arxiv-source.zip`, and `supplement-source.zip`. Its documents explain the twelve-point replacement proof, withdrawal of the old fourteen-point certificate, and independent formal comparison. Historical release assets are preserved with their original bytes.

The editable sources have subsequently been updated for the 1 December 2026 audit.
They include independent restored-centre proofs for `n=13,14,15` and clarify the
coverage of retained computations. These later source files are not the frozen
`v1.0.3` source ZIPs; rebuilding them must not be advertised as matching those
historical source checksums. The manuscript titles and original paths remain unchanged.

The [dated manuscript files](../publication/2026-12-01/README.md) provide the
reviewed current PDFs (13 and 11 pages) and their deterministic source ZIPs,
with the same standard filenames and a separate checksum manifest.

The current proof archive is `Erdos506.zip`, SHA-256 `851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd`. See [SOURCE_BUILD_AUDIT.md](../SOURCE_BUILD_AUDIT.md) for the actual PDF build and visual checks.

## Reproducing source ZIPs

From the repository root:

```bash
python3 tools/make_deterministic_zip.py --base paper \
  --output /tmp/arxiv-source.zip \
  paper/main.tex paper/main-sections paper/references.bib
python3 tools/make_deterministic_zip.py --base paper \
  --output /tmp/supplement-source.zip paper/supplement.tex
```

To reproduce the historical ZIP checksums in [ASSET_SHA256SUMS.txt](../ASSET_SHA256SUMS.txt), run these commands from commit `ca4b7c301ff0c5daa46d18bb07afc858c3fad533`, whose paper sources still match the frozen release. To build the current revision, use the current sources and record new checksums. Compile with the standard packages named in the preambles; repeat until references are stable. PDF bytes can depend on the TeX installation, so source reproducibility and the published PDF checksums are stated separately.
