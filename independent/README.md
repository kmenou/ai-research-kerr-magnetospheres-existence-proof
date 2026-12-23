# Checks written separately from the original programs

An error in a formula that the paper and the programs share would not be found by running the programs again. The scripts here were therefore written from the text of the paper, or from the Kerr metric alone, without using the original code. They were written by an AI assistant (Claude) that had also read the original code, so they are separate, but they are not the work of a second group.

Apart from `constants.py`, `reduction.py`, `extremal.py` and `log_coefficient.py`, they compare at sample points. Such a comparison can find an error. It does not prove an inequality, and the proof does not use it.

| Script | What it compares | Kind |
|---|---|---|
| `reduction.py` | the reduction from Maxwell's equations on Kerr to the equation that is solved, 17 identities | exact rational arithmetic at random points |
| `extremal.py` | the formulas behind Section 24.8 of the paper, on the pole of the horizon at extremal spin | symbolic |
| `constants.py` | the scalar inequalities in the text that lead from the checked bounds to the convergence of the iteration, for all bands (789 inequalities) | ball arithmetic |
| `trial.py`, `specs.py` | a second reader for the trial fields, and the constants of each chart typed from the tables of the paper | used by the others |
| `maxwell.py` | puts each trial field into Maxwell's equations directly and reports the force on the current, the sign of F², and the direction of the energy flux | sample points |
| `quadform.py`, `formpoint.cpp`, `compare_form.py` | derives the Hermitian form of the central inequality again, by automatic differentiation of the energy density, and compares it entry by entry with the matrix in the box program | sample points |
| `slow_pivots.py` | the same form on the slow charts B to I and T | sample points |
| `compare_real.py` | derives the quadratic form of the local uniqueness theorem again, from the energy density and the multiplier. Checks the inequality for finite differences of two solutions, and compares with the enclosures of the original program | sample points |
| `compare_residual.py` | the polynomial residual of the original programs against the physical force from `maxwell.py` | sample points |
| `norm_check.py` | estimates the residual norm and compares it with the proved bound | sampling |
| `derivative_tables.py` | the bounds for the partial derivatives up to third order against derivatives computed at sample points | sample points |
| `two_variations.py` | the estimate for two variations of the flux (Lemma 11 of the paper and its versions for the other bands) against third derivatives of the energy density | sample points |
| `axis_slope.py` | the expansion of the field line rotation next to the axis (Section 17 of the paper) against the loads of the trial fields | numerical |
| `band_check.py` | the exact solution near the equator for a given spin 0 < a ≤ 1, by a second recursion | ball arithmetic at sample points |
| `power_curve.py`, `small_spin_fit.py`, `small_spin_constants.py` | the power of the trial fields and its expansion at small spin | numerical |
| `log_coefficient.py` | the coefficient of x⁶ log x in the normalized power, x = 2MΩ_H, equal to (9−π²)/875 | symbolic |

`verify.py list own` shows the ones that the runner knows. `norm_check.py`, `power_curve.py`, `small_spin_fit.py` and `small_spin_constants.py` are run by hand. Their docstrings give the arguments.
