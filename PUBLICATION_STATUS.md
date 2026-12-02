# Publication status

## Current repository edition — 2 December 2026

The [current solo manuscript](publication/2026-12-02/README.md) distinguishes Paliy’s contribution, the joint arXiv paper, the external Lean result and the available SAT proof traces. The existing tagged release is v1.0.3.

## Fresh checks and later source revision — 1 December 2026

All nine public `v1.0.3` assets were independently downloaded into the fresh
audit workspace and matched their published lengths and SHA-256 values. ZIP
integrity checks also passed. This successful consumer-download check is later
than the blocked workspace attempt recorded below; the earlier record remains
as a dated event.

The [1 December manuscript files](publication/2026-12-01/README.md) include the
independent finite-case repairs from the [new audit](verification/audit/2026-12-01/README.md).
They have their own checksums and do not overwrite any release asset. The
historical publication receipt below continues to describe the frozen release,
not the later source changes. No new release, arXiv submission or journal
acceptance is asserted by this source update.

## Release publication — 30 November 2026

**Release [v1.0.3](https://github.com/DenisUkranian/erdos-506-circles/releases/tag/v1.0.3) was published successfully on 30 November 2026.** It is public, not a draft or prerelease, and is the Latest release.

- Release ID: `463827634`.
- Immutable tag target: `dbb0aa5f8b96d43a0b21df913f0b77a68708e058`.
- Reviewed source tree: `3075d2d042ce54ab020ad7fb298d67a4c9360b5d`.
- Published assets: nine, with the existing standard filenames retained.
- Canonical `Erdos506.zip`: 14,134,351 bytes; SHA-256 `851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd`.
- `ASSET_SHA256SUMS.txt` SHA-256: `5b5b4188751969a43c8c13a40526ad6bea0591df2f446d145acf0c56725e9f6c`.

## Successful publication checks

[GitHub Actions run 46492788183](https://github.com/DenisUkranian/erdos-506-circles/actions/runs/46492788183) completed successfully. It rebuilt the archive and source ZIPs from the committed inputs, matched the frozen asset manifest, ran the quick and structural checks, reran the complete corrected n12 proof, verified the positive n14 pseudoline trace, published the release, downloaded all release assets, and matched their byte checksums.

After publication, a separate GitHub API read confirmed that all nine public asset digests and sizes match the frozen local bytes and that the release is Latest. The mathematical audit completed before publication is documented separately in [FINAL_RELEASE_AUDIT.md](FINAL_RELEASE_AUDIT.md); the publication workflow does not claim to rerun the entire Lean development or all finite cases.

The attempted additional unauthenticated download into the audit workspace was blocked by its network proxy (`403 Forbidden`; the execution tool reported network approval cancelled). No independent workspace consumer-download success is claimed. This limitation is separate from the successful actual release download and checksum verification in GitHub Actions and the matching public API digests.

The machine-readable [publication receipt](verification/audit/publication/v1.0.3-receipt.json) records these distinct checks and includes the unsuccessful workspace attempt for transparency.

## Existing links and historical objects

The repository name, manuscript titles, original source paths, and existing standard PDF/archive names are unchanged. Both historical release pages now carry a prominent link to the correction; their titles, tags, asset IDs, filenames, sizes, and digest values were checked unchanged.

- `v1.0.0` remains at `2c0ac1483d63747884b0735998e5c4d736f1f153`.
- `v1.0.2` remains at `0fecffaecd3a53999aaef1b8a23a4665088af938`.

An old version-pinned URL still identifies the original historical bytes. It has not been silently repointed to the corrected proof. For an always-current archive link, use [releases/latest/download/Erdos506.zip](https://github.com/DenisUkranian/erdos-506-circles/releases/latest/download/Erdos506.zip).

The original solo manuscript’s arXiv submission and a Zenodo deposit are not claimed here. The later coauthored paper is [arXiv:2610.18918](https://arxiv.org/abs/2610.18918), with its own scope and authorship. Journal peer review and adjudicated priority are not claimed.
