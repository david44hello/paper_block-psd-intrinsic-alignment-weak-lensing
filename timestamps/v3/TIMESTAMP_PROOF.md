# Cryptographic Timestamp Proof — paper_block-psd-intrinsic-alignment-weak-lensing (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_block-psd-intrinsic-alignment-weak-lensing (v3)`
- **Proof Package Generated:** `2026-12-23 04:12:47 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `889687dc2f6d6ce0ba2541edd67de50c6c6651b9472a85cb4c7d87fe0a700f42`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:12:41 UTC** (signed by DigiCert, serial `0x75A1F352D1976C94596E3B6CE3C7BF58`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `block_psd_intrinsic_alignment_weak_lensing_v3_frozen.pdf` | 615,521 | `e730ea7de283c368577264f6e7a3e4364ea1b93093eeb53e1c0c7c1c55ba8c59` |
| `block_psd_intrinsic_alignment_weak_lensing_v3.tex` | 113,403 | `833a812e26f7e4d940ee66b7e54e283059e5755a1878461450c1e150fb276e3c` |
| `block_psd_intrinsic_alignment_weak_lensing_v3_source.zip` | 35,797 | `23cd1498d2fcf7328c2ee6be7bb44af33d728491e5017140395110605867b6d1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `889687dc2f6d6ce0ba2541edd67de50c6c6651b9472a85cb4c7d87fe0a700f42`) at **`2026-12-23 04:12:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `block_psd_intrinsic_alignment_weak_lensing_v3_frozen.pdf.tsr` certifies `block_psd_intrinsic_alignment_weak_lensing_v3_frozen.pdf` (SHA-256 `e730ea7de283c368577264f6e7a3e4364ea1b93093eeb53e1c0c7c1c55ba8c59`) at **`2026-12-23 04:12:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `889687dc2f6d6ce0ba2541edd67de50c6c6651b9472a85cb4c7d87fe0a700f42`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `block_psd_intrinsic_alignment_weak_lensing_v3_frozen.pdf.ots` certifies `block_psd_intrinsic_alignment_weak_lensing_v3_frozen.pdf` (SHA-256 `e730ea7de283c368577264f6e7a3e4364ea1b93093eeb53e1c0c7c1c55ba8c59`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551207
- **GitHub:** https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551207`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_block-psd-intrinsic-alignment-weak-lensing`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `block_psd_intrinsic_alignment_weak_lensing_v3_frozen.pdf` and `block_psd_intrinsic_alignment_weak_lensing_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
