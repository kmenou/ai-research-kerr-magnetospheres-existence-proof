# Verification report

This report describes a second run of all finite checks, made on 22 December 2026 on a different computer than the original one, and a check of the Lean project on 23 December 2026. It was carried out and written by Claude Opus 5.6, an AI system (see the statement on the use of AI in the paper). It is not a referee report, and it does not cover the analytic part of the proof.

## Result

- All 369 checks of `python verify.py all` passed. One check was added afterwards, `own.extremal` for Section 24.8 of the paper. It passes too.
- For 184 checks a log of the original run exists. In 178 of them the two runs agree in every number: box counts, lower bounds, digests of the output files, computed enclosures. In the other 6, all of them logs of derivative bounds at slow rotation (`E.jets` to `I.jets` and `T.jets`), the last printed digit of some numbers differs.
- For 40 checks there was no complete log of the original run. `records/` contains the log of the second run.
- The remaining 145 checks only pass or fail and have no record. Of these, 112 are comparisons with separately written code, and 33 are smaller steps, most of which prepare tables for other checks.
- Central formulas of the paper were derived and programmed a second time. The results agree (see below).

## The two runs

| | Original run | Second run |
|---|---|---|
| Processor and system | x86-64, Linux | Apple M2 Max (12 cores), macOS 27.2 |
| Compiler | GCC 14.2 | Apple clang 21.0 |
| Python | 3.12 | 3.12.14 |
| Packages | python-flint 0.9, NumPy 2.3, SciPy 1.17 | python-flint 0.9.0, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0, GMP 6.3.0 |
| Programs | the original ones | the ones in this repository. Two files differ from the original, see `proof/CHANGES.md` |

The second run used 8 processes and took about an hour and a half. The box checks depend on floating-point arithmetic of the processor. That two processors of different type and two compilers give the same box counts and bounds is good evidence that the compiler options do what they should.

The instructions were also tried on a fresh copy of the repository. It built without changes and passed `quick` (44 checks). With only the data package of chart 3 it passed `chart 3` (32 checks). No result differed from the records.

On 23 December 2026 the workflow in `.github/workflows` ran `quick` on one of GitHub's computers (x86-64, Ubuntu 26.04, GCC 15.2). All 44 checks passed. 43 of them have a record, and all 43 agree with it.

## What was compared

| Type of check | Compared | Outcome |
|---|---|---|
| Boxes (light surfaces, contours, Hermitian form), charts A, 6, 3, 4, 5, 10, 14 | for each of 128 parts per chart: boxes visited, boxes accepted, smallest bound | equal |
| Boxes for the comparison of two solutions, same charts | for each of 32 parts per chart: the same numbers | equal |
| Boxes for all 0 < d ≤ 1/64 | number of boxes and smallest bound, as given in the paper | equal |
| Residual, all 16 charts | digests of all coefficient files and values at the nodes | equal |
| Residual norms, contacts between charts, power, rotation, fluxes | printed enclosures | equal |

## Second derivations

The programs in `independent/` were written from the text of the paper or from the Kerr metric, without using the original code. Their author had read that code before, so this is a check against slips, not the work of a second group.

| What | Outcome |
|---|---|
| Reduction of Maxwell's equations on Kerr to the equation that is solved | all 17 identities hold exactly |
| Maxwell's equations evaluated directly on each of the 16 trial fields, 486 points | residual at most 8.7·10⁻²⁶ in the units of the paper; magnetically dominated and outward energy flux at every point |
| Hermitian form of the central inequality, derived again from the energy density | equal to the matrix in the box program within rounding at all points tried, charts A, 6, 3, 4, 5, 10, 14; positive at all points tried on B to I and T |
| Quadratic form of the local uniqueness theorem (Section 22), derived again from the energy density and the multiplier | lies in the enclosures of the original program at all points tried, charts A, 6, 3, 4, 5, 10, 14, also for finite differences of two solutions; the inequality holds at all points tried on all 16 charts |
| Residual of the original programs against the one computed from Maxwell's equations | equal to more than 100 digits at 12 points of each chart |
| Scalar inequalities in the text, all bands | 789 of 789 hold |
| Formulas behind Section 24.8, on the pole of the horizon at extremal spin | all hold |
| Bounds for the derivatives up to third order | respected at all points tried, all charts |
| Estimate for two variations of the flux (Lemma 11 and its versions for the other bands) | respected at all points tried, all charts, with a wide margin |
| Expansion of the rotation next to the axis (Section 17) | agrees with the loads of the trial fields on all charts; the slope at the axis vanishes at a = 0.894251259419, inside the proved enclosure |
| Exact solution near the equator, for a = 0.05, 0.3, 0.8, 0.95 and 1 | confirmed with a second recursion |

These comparisons are at sample points, except for the identities and the scalar inequalities. They are not part of the proof.

## The Lean project

| Step | Outcome |
|---|---|
| `lake build` with Lean 4.24.0 and mathlib v4.24.0, Apple M2 Max, macOS 27.2 | finished without errors or warnings |
| `Statements.lean`, which prints the hypotheses and conclusions | same output as `lean/KerrExtraction/evidence/statements.txt` |
| `Replay.lean`, which sends the declarations through Lean's kernel again | all 1,999 declarations of the 102 files accepted. Axioms used: `propext`, `Classical.choice`, `Quot.sound`. Same output as `evidence/replay.txt` |
| Search of the sources for `sorry`, `admit`, `axiom`, `native_decide` and `unsafe` | none found |
| Hypotheses of `Kerr.EM.force_free_extraction` compared with the paper | the solutions of Theorem 1 satisfy them. This comparison was made by reading, not in Lean |
| `extremal_axis`, `no_smooth_corner`, `subextreme_axis` and `corner_precise` compared with Section 24.8 of the paper | the statements agree. Also made by reading |

Mathlib was used with its prebuilt files and was not compiled again. The project also comes with a log of an external type checker, Nanoda (`evidence/external.txt`). That check was not repeated.

## Not verified

- **The analytic argument.** The programs take from the paper which inequalities are sufficient. Whether they are is a question for a reader, above all in Section 12 (solvability of the linearized equation), Section 6 (the energy) and Sections 7 to 13 (the estimates and the iteration).
- **The interval libraries.** Arb and GMP are trusted. So are the compilers and the processors.
- **The checks with large data files on Linux, in this repository.** The original run was on Linux, but with the original scripts. In its present form the repository has only been run there with `quick`.
- **Existence in a proof assistant.** The Lean theorems start from a field that exists. The construction of the field, the estimates and the finite checks are not formalized.

## How to repeat it

```bash
python verify.py all --again
```

The results are written to `work/report.json`, and the logs to `work/log`. The logs of the runs described here are in `records/`, and `records/SOURCES.tsv` says for each one which run it comes from.
