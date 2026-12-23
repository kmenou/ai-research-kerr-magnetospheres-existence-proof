# Which copies are identical

The stage folders contain copies of the same programs. In this table, stages separated by commas have byte-identical files, and a semicolon separates different versions. The differences are the constants of the interval, the size of the data, and small improvements made along the way.

56 file names occur in more than one stage folder. 14 of them are identical everywhere.

| File | Stages |
|---|---|
| `analytic/audit.py` | 8, 10, 14 |
| `analytic/borders.py` | 3, 6, 8; 4; 5; 10; 14 |
| `analytic/complex_jets.py` | 8, 10, 14 |
| `analytic/constants.py` | 8, 10, 14 |
| `analytic/sensitivity.py` | 3, 4, 6, 8; 5; 10; 14 |
| `analytic/trace_mass.py` | 10, 14 |
| `geometry/box.hpp` | 3, 4, 5, 6, 8; 10; 14 |
| `geometry/check.cpp` | 3; 4; 5; 6; 8; 10; 14 |
| `geometry/jets.hpp` | 3, 4, 5, 6, 8, 10, 14 |
| `geometry/quadratic.hpp` | 3; 4; 5; 6; 8; 10; 14 |
| `geometry/shapes.hpp` | 3; 4; 5; 6; 8; 10; 14 |
| `numerical/equation.py` | 3, 4, 5, 6, 8, 9, 10, 14 |
| `numerical/linear.py` | 3; 4; 5, 6, 8, 9, 10, 14 |
| `numerical/method.py` | 3, 4, 5, 6, 8; 9; 10, 14 |
| `numerical/refine.py` | 3, 4, 5, 6, 8; 9; 10, 14 |
| `proof/ball.hpp` | 3, 4, 5, 6, 8, 9, 10, 14 |
| `proof/band.py` | 3, 4; 5, 10, 14 |
| `proof/contact.py` | 3; 4; 5; 6; 10; 14 |
| `proof/continuum.py` | 3; 4; 5; 6; 8; 9; 10; 14 |
| `proof/critical.py` | 3; 4; 5; 6; 10; 14 |
| `proof/egrid.py` | 3; 4; 5; 6; 10, 14 |
| `proof/enclose.py` | 3; 4; 5; 6; 8; 9; 10; 14 |
| `proof/hemisphere.py` | 3; 5; 6; 10; 14 |
| `proof/jetsreal.py` | 8; 9 |
| `proof/jobs.py` | 3; 4; 5; 6; 8; 9; 10; 14 |
| `proof/link.py` | 3; 4 |
| `proof/measure.py` | 3; 4; 5; 6; 8; 9; 10; 14 |
| `proof/observable.py` | 3; 4; 5; 6, 8; 10; 14 |
| `proof/pilot.py` | 3; 4; 5; 6; 8; 9; 10; 14 |
| `proof/program.py` | 3, 4, 5, 6, 10, 14; 8, 9 |
| `proof/radmass.py` | 8, 9 |
| `proof/reals.py` | 3; 4; 5; 6; 10, 14 |
| `proof/records.py` | 3, 4, 6, 8; 5; 10, 14 |
| `proof/rjets.py` | 3, 4, 6; 5; 8; 10; 14 |
| `proof/source.py` | 3; 4; 5; 6; 8; 9; 10; 14 |
| `proof/spinbounds.py` | 8; 9 |
| `proof/tables.py` | 3; 4; 5; 6; 8; 9; 10; 14 |
| `proof/tensor.cpp` | 3, 4, 6, 8; 5, 10, 14; 9 |
| `proof/tensor.py` | 3; 4; 5, 10, 14; 6; 8; 9 |
| `proof/test_tensor.py` | 3; 4; 5, 10; 6; 8; 9; 14 |
| `proof/walltrace.py` | 3, 4; 5, 10, 14 |
| `real/build_jet.py` | 3, 4, 5, 6, 8, 10; 14 |
| `real/differential.hpp` | 3, 4, 5, 6, 10, 14; 8 |
| `real/models.hpp` | 3, 4, 5, 6, 8, 10, 14 |
| `real/positive.cpp` | 3; 4; 5; 6; 8; 10; 14 |
| `real/real.hpp` | 3, 6; 4; 5; 8; 10; 14 |
| `real/realbox.hpp` | 3, 4, 5, 6, 8; 10; 14 |
| `spectral/box.hpp` | 7, 8, 10, 14 |
| `spectral/march.py` | 7; 10, 14 |
| `spectral/sturm.cpp` | 7; 10; 14 |
| `spectral/weights.py` | 7, 10, 14 |
| `trial/cleared.py` | 3, 4, 5, 6, 10, 14 |
| `trial/model.py` | 3, 4, 5, 6, 8, 9; 10; 14 |
| `trial/physical.py` | 8, 9 |
| `trial/tail.py` | 3, 4, 5, 6, 10, 14; 8; 9 |
| `trial/verify.py` | 3, 4, 5, 6, 8, 10, 14 |

Files that occur in one stage only (its number is in parentheses): `geometry/wall.cpp` (5), `proof/budget.py` (3), `proof/capbounds.py` (3), `proof/contacts.py` (8), `proof/dilog.py` (8), `proof/locus.py` (3), `proof/longcontact.py` (8), `proof/nearzero.py` (8), `proof/onset.py` (5), `proof/poleforce.py` (9), `proof/ratio.py` (8), `proof/risebounds.py` (8), `proof/slope.py` (8), `proof/tip.py` (9), `real/compare.py` (8), `real/every.cpp` (8), `spectral/profile.cpp` (8), `spectral/profile.py` (8), `spectral/wall.py` (8), `uniform/box.hpp` (8), `uniform/jets.hpp` (8), `uniform/quadratic.hpp` (8), `uniform/shapes.hpp` (8), `uniform/uniform.cpp` (8).
