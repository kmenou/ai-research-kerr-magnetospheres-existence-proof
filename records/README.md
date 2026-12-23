# Records of earlier runs

`verify.py` compares each new run with these files and reports `agrees with the record` or `DIFFERS FROM THE RECORD`. Timings and local paths have been removed.

| Folder | Content |
|---|---|
| `boxes/` | for each chart, one line for each of the 128 parts of the region: kind of test, spin interval, boxes visited, boxes accepted, smallest bound |
| `real/` | the same for the comparison of two solutions, 32 parts |
| `files/` | SHA-256 digests of the coefficient files (`mass`) and of the values at the nodes (`nodes`) of the residual calculation |
| `logs/` | printed output of all other checks |
| `SOURCES.tsv` | where each record comes from |

**Kind of test** in `boxes/`: 0 is the coefficient bounds on the whole strip, 1 the two deformed contours, 2 the light surfaces on the real axis, −1 the Hermitian form.

**Origin.** Most records are the logs of the original run on Linux. Where no complete log of it exists, the record is from the second run (see `VERIFICATION.md`), and `SOURCES.tsv` says `rerun`.

**Last digits.** In some logs of derivative bounds (`*.jets`) the last printed digit depends on the machine. For these files `verify.py` accepts a difference in the last digit and says so.
