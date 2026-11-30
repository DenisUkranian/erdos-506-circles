# Publication status

The correction dated 30 November 2026 is version `v1.0.3`. It preserves the repository name, manuscript titles, existing source paths, and standard release asset names. The canonical archive SHA-256 is `851dbe38d070b2df1f877a4409eefb5a2933d586a7fa8511f58083c9851536fd`.

Publication is performed by `.github/workflows/publish-v1.0.3.yml` from the frozen reviewed source and asset set. The workflow authenticates its immutable predecessor, rebuilds the archive, checks the asset manifest, runs integrity/structural checks, publishes the new version, and compares newly downloaded public bytes. Its successful completion is the publication receipt; a failure must not be described as a completed upload.

The mathematical and computational checks completed before publication are in [FINAL_RELEASE_AUDIT.md](FINAL_RELEASE_AUDIT.md). They are distinct from the publication workflow’s packaging checks. The formal proof is independently attributed to Rafał Wrona and is replayed through the pinned sources in `verification/lean/`.

Historical `v1.0.0` and `v1.0.2` tags and assets remain unchanged. Those old URLs preserve access to the original versions and their checksums; they do not identify the corrected proof. The correction notice and current README direct readers to the new release.

The original solo manuscript’s arXiv submission and a Zenodo deposit are not claimed here. The later coauthored paper is [arXiv:2610.18918](https://arxiv.org/abs/2610.18918), with its own scope and authorship. Journal peer review and adjudicated priority are not claimed.
