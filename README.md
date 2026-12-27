# Mean Curvature Flow Never Fattens Compactly Separating 2-Spheres or Generic Orientable Surfaces in Bounded-Geometry 3-Manifolds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/GNBQQ.BSWVH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25680862  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25627321

## Abstract

Building on the curved multiplicity-one, compactness, local-scale, and tangent-flow-uniqueness framework established in the companion paper (doi:10.5281/zenodo.25614218), we prove global non-fattening well-posedness, curved Huisken genericity, almost-regularity of innermost and outermost flows, and equality of the fattening and discrepancy times for compactly separating closed surfaces evolving by mean curvature flow in any connected complete smooth Riemannian three-manifold (N^3, g) of bounded geometry (Theorems 1.1–1.3). Specifically: (i) for every smoothly embedded two-sphere bounding a compact smooth domain in (N^3, g), the level-set flow on [0, ∞) is non-fattening, coincides with the innermost and outermost flows M^±, is bounded almost-regular on every finite [0, T), is the unique bounded almost-regular flow starting from Σ, and has only multiplicity-one round spherical or round cylindrical finite-time singularities; (ii) for every smooth nested one-parameter normal foliation of compactly separating closed orientable surfaces in (N^3, g), all but at most countably many slices have non-fattening, uniquely determined bounded almost-regular flows on [0, ∞) with only multiplicity-one spherical or cylindrical finite-time singularities, and the corresponding generic sets are open and dense on every finite horizon [0, T] and comeager (dense G-delta) on [0, ∞); and (iii) for every compactly separating closed orientable surface in (N^3, g) of arbitrary genus, both M^+ and M^- are bounded almost-regular on every finite [0, T) (so all multiplicity-one, end-structure, stratification, and tangent-flow-uniqueness theorems of the companion paper apply unconditionally to M^±), and the fattening and discrepancy times satisfy T_fat = T_disc on [0, ∞). Our proof avoids global Euclidean entropy, finite extinction, compactness, and orientability of (N^3, g) via intrinsic curved Z/2Z-cyclic elliptic regularization with a canonical open BV representative and 4-dimensional product quartic-kernel clearing-out, quantitative buffered neck transitions and homological genus monotonicity up to the first nongeneric time T_gen, a curved transfer of the one-sided density drop along smooth nested normal foliations, and an open-slab BV extinction estimate for compact ambient components.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/tree/main/lean

## Contents

- `paper/curved_mcf_generic_nonfattening_v2.pdf`: the paper (v2, 47 pages).
- `paper/curved_mcf_generic_nonfattening_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 11:10:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981549** (`2026-12-25 11:52:22 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:55:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981823** (`2026-12-27 10:32:24 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
