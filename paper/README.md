# Paper files

The manuscript title and existing source paths are unchanged:

- `main.tex`, with sections in `main-sections/`;
- `supplement.tex`, the computational supplement and verification manual;
- `references.bib`, machine-readable bibliography metadata.

The corrected [v1.0.3 release](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3) keeps the asset names `erdos506_preprint.pdf`, `erdos506_computational_supplement.pdf`, `arxiv-source.zip`, and `supplement-source.zip`. Both documents now explain the twelve-point replacement proof, withdrawal of the old fourteen-point certificate, and independent formal proof. Historical release assets are preserved with their original bytes.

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

Compare with the corresponding entries of [ASSET_SHA256SUMS.txt](../ASSET_SHA256SUMS.txt). Compile the sources using a TeX installation with the standard packages named in their preambles; repeat until references are stable. PDF bytes can depend on the TeX installation, so source reproducibility and the published PDF checksums are stated separately.
