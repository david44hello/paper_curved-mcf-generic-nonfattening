# Cryptographic Timestamp Proof — paper_curved-mcf-generic-nonfattening (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_curved-mcf-generic-nonfattening (v2)`
- **Proof Package Generated:** `2026-12-27 09:55:31 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3542246c1a700f1d2f79e05dbb079a4d780091017c44592009449428f8054a51`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 09:55:25 UTC** (signed by DigiCert, serial `0x5104B731FA05C3542792B97133ABB272`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981823 at 2026-12-27 10:32:24 UTC** (block hash `0000000000000000000118a5067d856ecb43bfbf5966b7db3b89caf245adc934`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `curved_mcf_generic_nonfattening_v2.pdf` | 898,037 | `3663500bdabbf5c8999e5c4ecd1f893c1f3fab5064466db227202abff91fa1df` |
| `curved_mcf_generic_nonfattening_v2.tex` | 276,562 | `e32a87a42017284b0f39c68df272bf34672a3181ca7a787b12a10a97a6b2a4d7` |
| `curved_mcf_generic_nonfattening_v2_source.zip` | 73,927 | `d2e764ba3f1d4f7e0c69c57ec64d539d745ccaf09e9104200189251113fd4caf` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3542246c1a700f1d2f79e05dbb079a4d780091017c44592009449428f8054a51`) at **`2026-12-27 09:55:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `curved_mcf_generic_nonfattening_v2.pdf.tsr` certifies `curved_mcf_generic_nonfattening_v2.pdf` (SHA-256 `3663500bdabbf5c8999e5c4ecd1f893c1f3fab5064466db227202abff91fa1df`) at **`2026-12-27 09:55:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3542246c1a700f1d2f79e05dbb079a4d780091017c44592009449428f8054a51`) — **Confirmed in Bitcoin block #981823 at `2026-12-27 10:32:24 UTC`** (block `0000000000000000000118a5067d856ecb43bfbf5966b7db3b89caf245adc934`).
- **OpenTimestamps (`.ots`):** `curved_mcf_generic_nonfattening_v2.pdf.ots` certifies `curved_mcf_generic_nonfattening_v2.pdf` (SHA-256 `3663500bdabbf5c8999e5c4ecd1f893c1f3fab5064466db227202abff91fa1df`) — **Confirmed in Bitcoin block #981823 at `2026-12-27 10:32:24 UTC`** (block `0000000000000000000118a5067d856ecb43bfbf5966b7db3b89caf245adc934`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25680862
- **GitHub:** https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25680862`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_curved-mcf-generic-nonfattening`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `curved_mcf_generic_nonfattening_v2.pdf` and `curved_mcf_generic_nonfattening_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
