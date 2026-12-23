# The programs of the proof

These are the programs that verify the finite inequalities used in the paper. They were taken from the research archive with two small changes (see `CHANGES.md`). Normally you do not call them directly: `verify.py` in the main folder runs them with the right settings and evaluates the results.

Each `stageN` folder belongs to one interval of spins, or to the slow charts. The numbers are historical.

| Folder | Charts | Section of the paper |
|---|---|---|
| `stage3` | 3 (first band, where the paper gives the full arguments) | Sections 5 to 22 |
| `stage4` | 4 | Appendix A |
| `stage5` | 5 | Appendix A |
| `stage6` | 6 | Appendix A |
| `stage8` | A, B, the box check common to 0 < d ≤ 1/64, and joins between the slow charts | Appendix C |
| `stage9` | C to I, T | Appendix C |
| `stage10` | 10 | Appendix D |
| `stage14` | 14 | Appendix D |
| `stage7` | parts used for the results on the power and the rotation law, and for two subjects that are not in the paper: outgoing exponents, solutions near the axis | Appendix B |
| `fluxtube` | the exact solution near the equator at every spin 0 < a ≤ 1 | separate note |

## What is in a stage folder

| File | Purpose |
|---|---|
| `trial/cleared.py`, `trial/physical.py` | the residual of the equation, cleared of denominators, as a polynomial in the trial field |
| `proof/source.py` | reads the trial field exactly |
| `proof/tensor.py`, `proof/tensor.cpp`, `proof/ball.hpp` | arithmetic with large integers and error radii |
| `proof/enclose.py`, `proof/continuum.py`, `proof/measure.py` | bounds for the Chebyshev coefficients of the residual, and from them the two residual norms on the whole interval of spins |
| `proof/tip.py` (`stage9`) | the same for the interval T, which reaches down to zero spin |
| `proof/test_tensor.py` | compares the integer kernel with matrix products in Arb |
| `proof/tables.py` | tables of the trial field for the box checks |
| `geometry/check.cpp` | the box checks: coefficient bounds, light surfaces, distance to them, positivity of the Hermitian form |
| `uniform/uniform.cpp` (`stage8`) | the box check for 0 < d ≤ 1/64 |
| `analytic/borders.py`, `analytic/sensitivity.py`, `analytic/trace_mass.py` | bounds for partial derivatives and scalar constants |
| `proof/rjets.py`, `real/positive.cpp` | tables and boxes for the comparison of two real solutions |
| `proof/contact.py`, `proof/link.py`, `proof/contacts.py`, `proof/longcontact.py` | distance between two trial fields at a common spin |
| `proof/hemisphere.py` | bounds for the rotation law near half the speed of the hole. The comparison theorem on charts 3 and 6 uses them |
| `proof/critical.py`, `proof/band.py`, `proof/walltrace.py`, `proof/locus.py`, `proof/budget.py`, `proof/capbounds.py`, `proof/onset.py`, `geometry/wall.cpp` | power and rotation |
| `proof/slope.py`, `proof/spinbounds.py`, `proof/jetsreal.py`, `proof/nearzero.py`, `proof/dilog.py`, `proof/risebounds.py`, `proof/ratio.py`, `proof/radmass.py`, `proof/poleforce.py` | power and rotation at slow spin |
| `spectral/*` | outgoing exponents (not in the paper) |

The fifth argument of `geometry/check.cpp` selects the test: `0` tests the coefficient bounds on a straight strip, `1` the distance to the light surfaces and the coefficient bounds on the two contours, `2` the light surfaces on the real axis, and `-1` the Hermitian form of the proposition "Interval inequality".

`numerical/` holds the collocation grid and the interpolation that the readers need. The programs that computed the trial fields in the first place are not included. The proof does not depend on how the trial fields were found.

## Copies

The stage folders contain copies of the same programs with the constants of each interval, and later copies have small improvements. We kept them as they were run. `COPIES.md` lists for every file name which copies are identical.

## Arithmetic

- The residual uses Arb balls through python-flint, and integers of 448 bits with an error radius.
- The box checks use IEEE double precision with rounding to nearest. Every component of an enclosure is widened by more than the accumulated rounding error. The bound for that error assumes that the compiler neither fuses nor reorders operations. `verify.py build` sets `-ffp-contract=off -fno-fast-math`. Do not build with other settings.
- `spectral/sturm.cpp` needs the 80-bit `long double` of x86 processors. On Apple silicon it is built for x86-64 and runs under Rosetta 2.
- The tests are Python assertions. `verify.py` refuses to run with `python -O`.
