# The Lean 4 project: energy flux and extremal spin

The folder `KerrExtraction/` is a Lean project by GPT 6.3 Astra, copied here without changes. Its own `README.md` describes all its results. The paper uses two of them, in the sections "The energy flux in Lean" (24.7) and "Extremal spin in Lean" (24.8).

## What it proves

**Energy flux.** `Kerr.EM.force_free_extraction` is a conditional theorem. It takes a stationary axisymmetric force-free field on the northern exterior of a Kerr black hole, 0 < a ≤ M, that is regular on the axis and at both ends and whose flux increases from the axis to the plane. It proves that every magnetic surface then rotates with 0 < Ω < Ω_H and carries energy outward, and that the total power is positive. The rotation law, the current, their signs and the two end conditions are derived. They are not hypotheses.

**Extremal spin.** `Kerr.EM.Magnetosphere.no_smooth_corner` is about a = M, where the paper constructs no field. If a field of the same kind is given there, its flux function cannot be smooth at the pole of the horizon, the point where the horizon meets the axis. Two further conditions enter: one component of the field is bounded near the horizon away from the axis, and at one radius the flux density on the axis is positive and two components are differentiable there. A field that is smooth up to the horizon and the axis satisfies them unless its flux density vanishes on the whole axis.

Neither theorem proves that such a field exists. Existence for 0 < a ≤ √1155/34 M is the subject of the paper, and it is not formalized. Existence at a = M is not treated.

| Lean name (namespace `Kerr`) | Statement in the paper |
|---|---|
| `Spin.currents` | the energy and angular momentum carried by the field, behind the formula for the power, `powerdef` |
| `EM.solution_iff_stream` | the reduction of the force-free equations to one stream equation (Section 2) |
| `EM.Magnetosphere.signed` | the two end conditions, `ends` |
| `EM.force_free_extraction` | Theorem 1 (iv): 0 < Ω < Ω_H, outward energy flux on every surface, positive total power |
| `EM.Magnetosphere.extremal_axis` | Section 24.8 (i): a = M, one component of the field is unbounded on the axis at the horizon |
| `EM.Magnetosphere.no_smooth_corner` | Section 24.8 (ii): a = M, the flux function is not smooth at the pole of the horizon |
| `EM.Magnetosphere.subextreme_axis` | the value of the same component at the horizon for a < M, in Section 24.8 |
| `EM.Magnetosphere.corner_precise` | the logarithm at the pole, in Section 24.8 |

The complete hypotheses and conclusions, as Lean prints them, are in `KerrExtraction/evidence/statements.txt`. The project contains further results that the paper does not use.

## How to check it

Install [elan](https://lean-lang.org/install/), the tool that manages Lean versions. The commands are run in the folder `KerrExtraction`. The first one downloads Lean 4.24.0, mathlib and mathlib's prebuilt files.

```bash
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' KerrExtraction/*.lean | sort -u)
```

```bash
lake build
```

```bash
lake env lean -DwarningAsError=true Statements.lean
```

```bash
lake env lean -DwarningAsError=true --run Replay.lean
```

The third command prints the statements. The last one sends every declaration of the project through Lean's kernel again and stops if an axiom other than Lean's three standard ones is used. The script `scripts/verify.sh` does all of this in one go. It needs Bash 4 or later, and macOS comes with version 3.2.

The results of our run are in `../VERIFICATION.md`.
