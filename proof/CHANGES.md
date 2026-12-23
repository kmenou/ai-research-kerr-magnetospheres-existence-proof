# Differences from the research archive

The files in `stage3` to `stage14`, `stage7` and `tests` come from the research archive `Kerr-research-extended.zip` (22 December 2026). The files in `fluxtube` and `examples`, and `checks/bands.py`, come from the package `kerr-extension` that accompanied the collection of notes of 18 December 2026. Apart from the points below they are byte-identical to the originals.

## Changed

1. `stage14/proof/test_tensor.py`, line 52. The first test case used 36 spin nodes for a panel of degree 36. The transform needs more nodes than the degree, so the test stopped with an assertion. It now uses 38 nodes, `(0,704,38)` in place of `(0,704,36)`. This file only tests the integer kernel. It is not used in the calculation of the residual, and the residual on chart 14 is unaffected.
2. `stage7/rotation/median.py`, line 262. The result is written to the output folder of the run. The original overwrote the stored file `calculator/data/medianN.json`. The runner now compares the two.

## Added

- `compat/omp.h`: a short stand-in for OpenMP. The programs use it only for a clock, and `verify.py` runs the pieces in parallel itself. Remove the folder from the include path to use the OpenMP of your compiler.
- `checks/same.py`: compares regenerated files with stored ones.
- `COPIES.md`, `README.md`, and this file.

## Left out

- Programs that searched for the trial fields, and pilot studies: `run.py`, `sequence.py`, `seed.py`, `pilot.cpp` and others. The proof does not use them.
- The vectorized variants in `wide/`, which were used to make the first run faster.
- `stage8/analytic/secant.py`, `stage10/analytic/secant.py` and `stage14/analytic/secant.py`. They are exploratory and call a program that is not in the archive.
- The shell scripts `compile.sh`, `replay.sh` and `rebuild.sh`, whose work `verify.py` does, and `stage7/calculator/make_hashes.py`. The `README.md` in `stage7/calculator` still mentions `rebuild.sh`.
- The manuscripts and the notes.
