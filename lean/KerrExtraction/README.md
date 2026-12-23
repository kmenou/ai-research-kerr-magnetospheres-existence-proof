# Energy extraction on Kerr | Lean 4

The formalization covers the signed boundary theorem for a northern hemisphere
at mass one and spin `0 < a ≤ 1`. It includes the electromagnetic stress tensor,
integration in angle and azimuth, and a derivation of the two boundary signs.

## Reproduce

Use the [elan](https://lean-lang.org/install/) toolchain manager and Git. From
the directory containing this README run

```bash
bash scripts/verify.sh --cache
```

For a prepared checkout, omit `--cache`. The lock file pins mathlib and its
dependencies. The first run downloads Lean 4.24.0 and the dependencies. Cache
use is optional. If needed, the alternate mathlib cache can be selected with
`USE_FRO_CACHE=1 bash scripts/verify.sh --cache`. The directory `evidence/`
records results of checks.

The verifier runs `lake build`, prints hypotheses and conclusions with
`lake env lean Statements.lean`, then runs `lake env lean --run Replay.lean`.
The last step asks the same Lean kernel to check the project's declarations
again in an environment containing only external imports. It checks inclusion
of key declarations and rejects local axioms, unsafe or partial declarations
and transitive axiom dependencies outside `propext`, `Classical.choice` and
`Quot.sound`. Mathlib and Lean are the pinned upstream dependencies.

## Read the theorem at the desired level

| Lean name in namespace `Kerr` | Source under `KerrExtraction/` | Conclusion |
|---|---|---|
| `extraction_at` | Boundary.lean | Unique load formulas, signs, ratio and density at one positive label |
| `energy_extraction` | Profiles.lean | Signed profiles with continuous loads have positive power derivative and strictly increasing cumulative power |
| `Spin.currents` | Stress.lean | Densitized energy and angular momentum currents from the Kerr metric and field |
| `stress_energy_extraction` | Flux.lean | Physical surface integral between angles and over the hemisphere |
| `Slice.Regular.log_deriv` | Inverse.lean | Logarithmic derivative through the inverse angular coordinate |
| `RegularEnds.signed` | Ends.lean | Derivation of the signed equations from the end charts |
| `extraction_from_regular_ends` | Cap.lean | Derivative of the actual stress integral cut off at a flux label, and total luminosity |
| `RegularEnds.axis` | Reconstruction.lean | Under nonzero polar flux derivatives at both ends the continuous loads have Ω(0) = Ω_H/2 and H(0) = 0 |

The two equations in `SignedAt` are `qo H + p Ω = 0` and
`qi H + p (Ω_H − Ω) = 0`. For positive slopes and p > 0 the proof gives
`0 < Ω < Ω_H`, `H < 0` and
`dP/dp = −2π Ω H = π b p qo / (2(qo + qi)²) > 0`. Here `b = (a/r₊)²`.
With physical cap flux `Ψ = 2πp`, the derivative is `dP/dΨ = −ΩH`.
At the wall p = 1 the derivative is relative to [0,1]. At the pole the
signed equations leave Ω undetermined.

The geometric version uses t = 1 − cos θ, x = r₊/r and time T. Each slice
has C¹ angular flux from 0 to 1 with positive derivative away from the axis.
The two-form is the stationary axisymmetric ansatz in the manuscript.
It uses common continuous Ω(p), H(p) on all slices. The radial derivative is
arbitrary in this implication. Along every ray t > 0 the flux and angular
derivative approach their end data, and F_xt is bounded in the outgoing chart
at x = 0 and the ingoing chart at x = 1. No joint regularity at the endpoint
corners is required. All divisions by metric factors in the exterior and by
angular derivatives are guarded at the physical points where they are used.

This is a conditional theorem. It does not construct a global force-free
solution, prove uniqueness of the bulk field, determine the extremal
luminosity, or certify numerical data from earlier manuscripts.


## Additional results in this release

The direct theorem is `Kerr.EM.force_free_extraction` in MaxwellPower.lean.
Its input `EM.Magnetosphere` specifies a classical stationary axisymmetric
closed degenerate field obeying the force-free equations on the open box,
an increasing flux chart, angular regularity and two end conditions.
It does not take the profiles or the signs as input. See FieldEquations.lean,
MaxwellEnds.lean and the complete statements in evidence/statements.txt.
EndPower.lean verifies the horizon and infinity integrals in regular charts.
The transverse end components may be chosen arbitrarily. This computation
does not infer their existence as limits.

The theorem `Kerr.EM.Magnetosphere.peak` gives equality in the horizon
power ceiling precisely when the end slopes match at every positive label.
In `Nonextinction.lean`, let B bound the larger of the two end integrals
of the squared angular flux density over t in [0,1]. Then

    π b / (32 B log²(8 B)) ≤ P_N ≤ π b B / 4.

The logarithm is natural. As a → 1, vanishing power forces the maximum of
the two integrals to tend to infinity. See also Kerr.extremal_log_law in
LogLaw.lean for the corner law under its extra compact-band and polar assumptions.
The Example files test boundary compatibility without a force-free claim.

## Independent type checker

The external test uses leanprover/lean4export revision
`f7f95b22c1bff79cfbec7f32c13ced73a1b4fdcd` built with
`lake build` and ammkrn/nanoda_lib revision
`7aa17cf6d5aca6a298db935f5a317076db2d1e25` built with
`cargo build --release --locked` in separate checkouts. Set LEAN4EXPORT
and NANODA to absolute paths to the resulting lean4export and nanoda_bin.
Run `bash scripts/external.sh` using Bash 4+ and Python 3.
The evidence records a full root coverage check and the result of Nanoda's
Rust type checker on the exported terms including their dependencies.


## Expanded result map

Statements.lean displays the hypotheses and conclusions of the following
results. Names are relative to namespace Kerr. The proof requires no
numerical data, no assumed spin expansion and no spin-dependent solver.

* EM.force_free_extraction is the main component-level result. It proves
  the stress flux formula, its derivative at every positive flux label
  including the relative derivative at one, and strict positivity. The
  ordinary derivative at interior labels is EM.Magnetosphere.cap_derivative_open.
* EM.solution_iff_stream and EM.Represented.force_identity give the
  stream equation in scalar form, including a converse. Theorem
  EM.Magnetosphere.light_conditions obtains first-order conditions at
  the two selected light surfaces. Extra crossings are not ruled out.
* EM.Magnetosphere.no_radial_patch rules out an angular-only flux on
  an open rectangle for a signed solution. EM.Solution.radial_classification
  concerns the larger class before the end conditions. Cone.Matches.exact_iff
  and Cone.Example give exact conical fields and check their singularities.
  None meets both end tests.
* EM.Magnetosphere.power_orders gives the limiting rotation, current
  derivative and small-cap power for arbitrary finite leading flux powers.
* EM.Magnetosphere.extremal_axis exhibits the divergence of the ingoing
  component along the axis for a positive horizon polar density when
  the exterior polar density tends to it.
* EM.Magnetosphere.concentration and EM.Magnetosphere.direct_log_finite
  compute the sign and the logarithmic correction for the radial derivative
  of the flux at fixed angle on the extremal horizon. These use EM.Bands
  for the ingoing component on fixed bands away from the pole.
* EM.Magnetosphere.no_smooth_corner excludes a jointly smooth angular flux
  on any closed rectangle touching the horizon pole at extremality given
  EM.Bands and EM.RegularPole on a single exterior sphere. Smoothness is
  ContDiffOn of all orders within the rectangle. The theorem permits
  nonsmooth behavior at this corner.
* power_liminf uses a pointwise limit of both slopes with regular limiting
  end data. strong_limit adds convergence of one weighted angular moment
  and gives convergence in integral of the absolute difference of the power
  densities and uniform convergence of the cumulative powers.

No theorem here constructs a global magnetosphere satisfying both signs.
Existence, uniqueness of the bulk field and the extremal numerical power
of any specific branch are separate questions.

