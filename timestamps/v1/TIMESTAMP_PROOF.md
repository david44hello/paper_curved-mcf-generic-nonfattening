# Cryptographic Timestamp Proof — paper_curved-mcf-generic-nonfattening (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_curved-mcf-generic-nonfattening (v1)`
- **Proof Package Generated:** `2026-12-25 11:10:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5b75b593e81d783ea92b6c896b310ff8dac3d68163ca8b130aab5f8dcbb057ae`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 11:10:21 UTC** (signed by DigiCert, serial `0x67122E1CC3527359F97AF0CEE7DCF098`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 11:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `curved_mcf_generic_263B.pdf` | 898,554 | `98489336e5e72f82d1e48d0805002bf71f26b207e56590b1912f9e3cf98c882d` |
| `curved_mcf_generic_263B.tex` | 275,931 | `893c6477f607067f546ae57d181b5ac195ab65647b77cdbaa34e76f680bc9231` |
| `curved_mcf_generic_263B_source.zip` | 73,730 | `38e39b545a164b146b22f7a81d831cf0fefc208bdfe16680eae0e839312577b3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5b75b593e81d783ea92b6c896b310ff8dac3d68163ca8b130aab5f8dcbb057ae`) at **`2026-12-25 11:10:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `curved_mcf_generic_263B.pdf.tsr` certifies `curved_mcf_generic_263B.pdf` (SHA-256 `98489336e5e72f82d1e48d0805002bf71f26b207e56590b1912f9e3cf98c882d`) at **`2026-12-25 11:10:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5b75b593e81d783ea92b6c896b310ff8dac3d68163ca8b130aab5f8dcbb057ae`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `curved_mcf_generic_263B.pdf.ots` certifies `curved_mcf_generic_263B.pdf` (SHA-256 `98489336e5e72f82d1e48d0805002bf71f26b207e56590b1912f9e3cf98c882d`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25627322
- **GitHub:** https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25627322`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_curved-mcf-generic-nonfattening/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_curved-mcf-generic-nonfattening`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_curved-mcf-generic-nonfattening (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `curved_mcf_generic_263B.pdf` and `curved_mcf_generic_263B.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
