# Cryptographic Timestamp Proof — paper_anderson-gaussian-random-waves-fractal-disorder (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_anderson-gaussian-random-waves-fractal-disorder (v1)`
- **Proof Package Generated:** `2026-12-20 07:39:57 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `dd8dd3d3fa26d13bf4697dda22226a43894b9e2ca4346e4d8ab6fda85fb2ae50`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 07:39:51 UTC** (signed by DigiCert, serial `0x3B440F4CCC64E92B7AA52F3EFC4CCBA1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 07:39 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `anderson_gaussian_random_waves_fractal_disorder_v1.pdf` | 581,479 | `ef72e3aa2836b1c6668ada20ba76a4cf158137588ed3fd90a5578726cf94e504` |
| `anderson_gaussian_random_waves_fractal_disorder_v1_source.zip` | 44,113 | `1f83b359dffc83702780b6dcd128f4aee0c11ebf4ddd5d2530e923888ad40dca` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `dd8dd3d3fa26d13bf4697dda22226a43894b9e2ca4346e4d8ab6fda85fb2ae50`) at **`2026-12-20 07:39:51 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `anderson_gaussian_random_waves_fractal_disorder_v1.pdf.tsr` certifies `anderson_gaussian_random_waves_fractal_disorder_v1.pdf` (SHA-256 `ef72e3aa2836b1c6668ada20ba76a4cf158137588ed3fd90a5578726cf94e504`) at **`2026-12-20 07:39:51 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `dd8dd3d3fa26d13bf4697dda22226a43894b9e2ca4346e4d8ab6fda85fb2ae50`) — **Pending Bitcoin confirmation — submitted 2026-12-20 07:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `anderson_gaussian_random_waves_fractal_disorder_v1.pdf.ots` certifies `anderson_gaussian_random_waves_fractal_disorder_v1.pdf` (SHA-256 `ef72e3aa2836b1c6668ada20ba76a4cf158137588ed3fd90a5578726cf94e504`) — **Pending Bitcoin confirmation — submitted 2026-12-20 07:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25442596
- **GitHub:** https://github.com/david44hello/paper_anderson-gaussian-random-waves-fractal-disorder/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25442596`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_anderson-gaussian-random-waves-fractal-disorder/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_anderson-gaussian-random-waves-fractal-disorder`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_anderson-gaussian-random-waves-fractal-disorder (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `anderson_gaussian_random_waves_fractal_disorder_v1.pdf` and `anderson_gaussian_random_waves_fractal_disorder_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
