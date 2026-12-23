# Energy-extracting force-free magnetospheres on Kerr black holes: paper, programs and data

**Version 0.1, 23 December 2026. Not peer-reviewed.**

**Authors:** Kristen Menou (University of Toronto), GPT 6.3 Astra and Opus 5.6

Blandford and Znajek's 1977 model of energy extraction from a rotating black hole is an expansion in small spin. The accompanying paper proves that the magnetosphere exists without that restriction:

> For every spin 0 < a/M ≤ √1155/34 ≈ 0.99957 the Kerr black hole admits a stationary, axisymmetric, magnetically dominated force-free field of split-monopole type that carries its rotational energy to infinity.

The proof is computer-assisted. The paper reduces the theorem to finitely many strict inequalities between explicit functions. This repository contains the paper, the programs that verify those inequalities in interval and exact arithmetic, and the results of earlier runs for comparison. The approximate solutions that the programs start from are attached to the release.

- **Paper:** ["Rotational energy extraction from Kerr black holes by force-free fields: a non-perturbative existence proof"](paper/paper.pdf), 228 pages. Its LaTeX sources are in the same folder.
- **Data:** 17 files, about 1.1 GB, attached to [release v0.1](https://github.com/kmenou/ai-research-kerr-magnetospheres-existence-proof/releases/tag/v0.1)

## AI-assisted research release

This repository belongs to Kristen Menou's research notebook [Experiments in AI-Assisted Research: Physics & AI Safety](https://kmenou.github.io/aips_website/ai_assisted_research_v0.1.html). The notebook describes the general workflow of these experiments and says how to read their results:

> "Unless a result is explicitly marked as independently verified, every reported result on this page should be read as provisional. Candidate arguments, code, and supporting materials are shared so that they can be inspected, tested, criticized, or refuted."

The section "Statements" of the paper says what each AI system did. `VERIFICATION.md` says what has been checked and what has not.

## Status

The paper has not been refereed. The finite checks were run on two different computers, and the results agree (see `VERIFICATION.md`). The analytic part of the proof is in the paper and has to be read there. A program that finishes without an error does not confirm it. The existence of the fields is not proved in a proof assistant. One step that follows it is: `lean/` contains a proof in Lean 4 that a field with the stated regularity carries energy outward. The same project proves that at extremal spin, where the paper constructs no field, such a field could not be smooth at the poles of the horizon.

## Quick start

You need Python 3.12, a C++20 compiler and the GMP library.

```bash
python -m pip install -r requirements.txt
```

```bash
python verify.py build
```

```bash
python verify.py quick
```

The last command takes about a minute and a half on a 12-core laptop. It runs all checks that need no large data file. They include the scalar inequalities of the argument, the box checks for every spin 0 < d ≤ 1/64 (d = 2MΩ_H), the full residual check for the chart that reaches down to zero spin, and the comparisons with separately written code.

For one band of spins, download its data package from the [release page](https://github.com/kmenou/ai-research-kerr-magnetospheres-existence-proof/releases/tag/v0.1) and run, for example:

```bash
python data/fetch.py kerr-data-3.zip
```

```bash
python verify.py chart 3
```

Chart 3 covers 0.667 ≤ a/M ≤ 0.914. The paper gives the full arguments for this one. The run takes about nine minutes on a 12-core laptop. With all data packages in place (1.1 GB), this runs everything behind the two theorems on existence and local uniqueness:

```bash
python verify.py existence
```

`python verify.py all` adds the results on the power and the rotation law, and checks for two subjects that are not in the paper (see the end of `CLAIMS.md`). A complete run takes about an hour and a half on a 12-core laptop.

The Lean project is separate from `verify.py`. See `lean/README.md` for the commands.

## What to look at

| File or folder | Content |
|---|---|
| `paper/` | the paper as a PDF, and its LaTeX sources |
| `CLAIMS.md` | each theorem, the parts of the paper that prove it, and the checks it needs |
| `VERIFICATION.md` | what was run, on which computers, with which results, and what was not verified |
| `verify.py`, `checks.py` | the runner, and the list of all checks |
| `proof/` | the original programs |
| `independent/` | checks written separately from the original programs |
| `lean/` | the Lean 4 project on the energy flux and on extremal spin |
| `data/` | digests of the data files, and tools to unpack and pack them |
| `records/` | results of earlier runs, with which `verify.py` compares a new one |

## How a result is judged

A check passes if all its programs end without an error. For a box check it is also required that every piece of the region is present and that no box failed. After that, `verify.py` compares box counts, bounds and digests with `records/`. A difference there is not a failure of the inequality, but it should be understood. All results go to the folder `work/`. A check that has passed is not repeated unless you give `--again`.

`python verify.py list` shows all checks with a short description. `python verify.py run 3.boxes` runs one of them and everything it needs.

## Portability

- The recorded runs were made on Linux with GCC (original run) and on macOS with Apple silicon and clang (second run). `quick` also passes on GitHub's Linux computers.
- The box checks rely on IEEE double precision without fused operations. The build sets the necessary options. Do not replace them.
- One program, `sturm.cpp`, needs the 80-bit floating-point format of x86 processors. On Apple silicon it is built for x86-64 and needs Rosetta 2. It belongs to the checks on outgoing exponents, which are not part of the paper.
- Windows has not been tried.

## Citing

See `CITATION.cff`, or use "Cite this repository" on GitHub.

## License

| What | License |
|---|---|
| the paper, the other documents, the data packages and the records | [Creative Commons Attribution 4.0](LICENSE-CC-BY-4.0) |
| all programs, and the Lean project | [Apache License 2.0](LICENSE) |

You may share, change and reuse everything here, commercially as well. For the paper and the data, name the authors, link to this repository and say what you changed. For the programs, keep the license text and the notices.
