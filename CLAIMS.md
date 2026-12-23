# What is claimed, and what each claim rests on

The theorems are proved by an argument in the paper together with finitely many inequalities that the programs verify. Both are needed. The programs do not check the argument: they would accept a correct inequality that is used in a wrong place.

This file lists, for each theorem, the parts that have to be read and the parts that have to be run. Names such as `3.boxes` are checks. `python verify.py run 3.boxes` runs one of them together with everything it needs, and `python verify.py list` describes them all. Labels such as `pivots` are the labels in the TeX source. Numbers refer to the paper. Sections 5 to 22 contain the full argument for chart 3, and the appendices what changes on the other charts.

The letter X stands for each chart in turn. A chart is a range of spins with its own approximate solution (see `data/README.md`). There are six charts at middle and high spin, 6, 3, 4, 5, 10 and 14, and ten slow charts, A to I and T. In `borders.S` and `sensitivity.S` the letter S stands for 3, 4, 5, 6, 8, 10 and 14, where 8 means the slow charts together.

Checks whose names begin with `own.` compare the central formulas with a second derivation, at sample points. They are described in `independent/README.md`. They can reveal a mistake that the text and the original programs share, but no theorem rests on them.

## Theorem 1: existence (`main`)

> For every 0 < a ≤ √1155/34 = 0.99956738… (M = 1) there is a stationary axisymmetric force-free field on the northern hemisphere of the Kerr exterior. Its flux increases from the axis to the equatorial plane. It is regular on the axis and the future horizon and outgoing at infinity, and magnetically dominated everywhere. Each magnetic surface rotates with 0 < Ω < Ω_H, carries energy outward, and crosses exactly two light surfaces.

| Step | In the paper | Kind | Checks |
|---|---|---|---|
| Maxwell's equations reduce to one equation for the angle, with the two end conditions built in | Sections 2, 3 | argument | none needed (`own.reduction` confirms the identities) |
| The ranges of the charts cover 0 < b ≤ 33/35 | Section 4, Section 47.6 | exact fractions | none needed (ranges in `data/README.md`) |
| The residual of the approximate solution is below the tolerance, for every spin of the chart | Sections 18, 19, and Sections 28, 35, 39, 47, 57, 63 | finite check | `X.kernel` (where present), `X.mass`, `X.nodes`, `X.final`; for T: `T.mass`, `T.final` |
| There are two simple light surfaces per magnetic surface, and the contours stay away from them (Lemma 6, `roots`) | Section 5 | finite check | `X.tables` and `X.boxes` for 6, 3, 4, 5, 10, 14 and A; for all 0 < d ≤ 1/64: `slow.boxes0`, `slow.boxes1`, `slow.boxes2` |
| The Hermitian form of the linearized equation is positive (Proposition 7, `pivots`) | Section 6 | finite check | the same; for 0 < d ≤ 1/64: `slow.boxes-1` |
| The trial fields B to I and T belong to the class that the common box check covers | Section 47 | finite check | `X.jets`, `B.radmass` |
| Energy estimate, traces, nonlinear remainder, pointwise bounds, behavior at infinity (Propositions 8, 12, 16; Lemmas 9 to 15) | Sections 6 to 11, and the changes for each band | argument with explicit constants | `borders.S`, `sensitivity.S`, `trace_mass.10`, `trace_mass.14`, `constants` |
| The linearized equation can be solved (Proposition 17, `inverse`) | Section 12 | argument | none |
| The iteration converges to an exact solution | Section 13, and the changes for each band | argument with explicit constants | `constants` |
| The field is regular at the axis and the horizon, and magnetically dominated | Sections 14, 25.8, 30, 38, 46, 54, 60 | argument, using bounds from the box checks | `horizon-factor`, and the box checks above |

Run them all, together with those of Theorem 2:

```bash
python verify.py existence
```

**What an expert should read first.** The step without any computer support is the solvability of the linearized equation (Section 12). It carries the passage from an estimate to an existence statement. Next comes the use of the reality of the two load variations in Section 6. Without it the form in Proposition 7 would not be positive.

## Theorem 2: one connected family, locally unique (`family`)

> The solutions can be chosen as one family, locally real analytic in the spin. At each spin, a solution in the comparison class whose functions D and q differ by at most 0.004 from those of the constructed one is equal to it.

| Step | In the paper | Kind | Checks |
|---|---|---|---|
| Two solutions close to each other are equal (Theorem 19, `realunique`) | Section 22, and Sections 27, 31, 38.3, 49, 58, 64 | argument and finite check | `X.real-tables` and `X.real` for the six charts and A; `slow.real` for 0 < d ≤ 1/64 |
| Bounds for the rotation near the axis that this theorem uses on charts 3 and 6 | Sections 21, 38, 39 | argument and finite check | `3.hemisphere`, `6.hemisphere` |
| Neighboring approximate solutions agree at a common spin | Section 24.4, and Sections 28.1, 35, 39.4, 47.6, 57, 63 | finite check | `6.contact`, `3.contact`, `3.link`, `4.contact`, `4.link`, `5.contact`, `10.contact`, `14.contact`; `A6.join`, `BA.join`, `BC.join`, `CD.join`, `DE.join`, `EF.join`, `FG.join`, `GH.join`, `HI.join`, `IT.join` |
| Analyticity in the spin | Section 14.4 | argument | none |

Uniqueness is local. The theorem does not exclude other solutions far away from this family.

## Theorems 3 to 28: the power and the rotation law

They need Theorems 1 and 2, the estimates for spin derivatives (Section 15, `transfer`, and Sections 32, 55, 61), and the checks below.

| Statement | Number | Spins | Checks |
|---|---|---|---|
| The power increases with the spin. Its ratio to πΩ_H²/3 has one maximum, 1.0472253982… at a = 0.83087061967…, and equals one again at a = 0.96528593212… (`mainpower`) | Theorem 3 | all | `6.critical`, `3.critical`, `4.critical`, `5.critical`, `10.critical`, `14.critical`; for slow spin the checks of Theorem 28 |
| Expansion of this ratio at small spin, 1 + (4/5)(67−6π²)/18·(2Ω_H)² + O(Ω_H^{7/2}) (`mainpower`, `dilestimate`) | Theorem 3, Proposition 27 | a → 0 | `slow.dilog`, `slow.dilog-real`, `slow.nearzero`, `slow.risebounds` |
| The ratio increases on the slow charts (`slowrise`) | Theorem 28 | d ≤ 33/160 | `X.slope` for A to G, `X.spinbounds`, `X.poleforce` for C to G, `A.ratio`, and the previous line |
| Four transition spins, among them the first with field lines slower than Ω_H/2 and the last with faster ones (`eventsresult`) | Theorem 5 | charts 6, 3, 4, 5 | `X.critical`, `3.walltrace`, `4.walltrace`, `5.onset`, `5.wall`, `3.capbounds`, `3.locus`, `3.hemisphere`, `5.hemisphere`, `6.hemisphere` |
| Between these two spins exactly one magnetic surface rotates at Ω_H/2, and its flux label increases with the spin (`onereturn`, `ordered`) | Theorems 22, 23 | charts 3, 4, 5 | `3.budget`, `3.band`, `4.band`, `5.band`, `3.turn`, `4.turn`, `5.turn` |
| All field lines rotate slower than Ω_H/2 on the two highest bands | Sections 56, 62 | charts 10, 14 | `10.hemisphere`, `14.hemisphere` |
| The flux inside a fixed cap, and Ω, the current and the power on a fixed flux surface, increase with the spin (`focus`) | Theorem 24 | charts 6, 3, 4, 5 | `X.flux` |
| The fraction of the power inside a fixed horizon cap increases with the spin; the spins at which the slower lines carry half the flux and half the power (`fractions`) | Theorem 25 | charts 6, 3, 4, 5 | `X.focus`, `X.flux`, `X.turn`, `X.power-series`, `X.caps-table`, `caps.inputs`, `caps` |
| The surface enclosing half the power (`halfsurface`) | Theorem 26 | charts 6, 3, 4, 5 | `X.median`, `X.power-series`, `caps.inputs` |
| A convergent series from the equator to the axis (`globalseries`) | Theorem 21 | all | no further ones |

`caps.evaluator` tests the numerical evaluator in `proof/stage7/calculator`. No theorem depends on it.

## Theorem 1 (iv) in Lean

> A stationary axisymmetric force-free field with the regularity that Theorem 1 provides has 0 < Ω < Ω_H on every magnetic surface and positive total power.

This implication is proved a second time in Lean 4, by `Kerr.EM.force_free_extraction` in the folder `lean/`. The existence of the field is a hypothesis there. That the solutions of Theorem 1 satisfy the hypotheses is shown in the paper, in the section "The energy flux in Lean". `lean/README.md` lists the statements that correspond to each other. The commands of `verify.py` do not run Lean.

## Extremal spin in Lean (Section 24.8)

> At a = M a field of the kind considered here is not smooth at the poles of the horizon.

This is proved in Lean by `Kerr.EM.Magnetosphere.no_smooth_corner`, under the conditions listed in the paper. The field is a hypothesis: neither Lean nor the paper constructs one at a = M. No other statement of the paper depends on this one. The paper explains the reason with a short calculation, and the check `own.extremal` confirms its formulas.

## Checks for two subjects that are not in the paper

The command `python verify.py all` also runs these. The theorems above do not use them.

### Outgoing exponents at infinity

Bounds for the powers of the radius in the expansion of the solution at infinity: `slow.wall`, `X.angular-table`, `X.angular`; `outer.march7`, `outer.march10`, `outer.march14`, `X.weights`, `X.outer`.

### A separate exact solution near the equator, at every spin

For every 0 < a ≤ 1, the extremal spin included, explicit data on the equatorial plane determine a force-free field on the flux surfaces |p − 1| < 1/5000. It is magnetically dominated and carries energy from the horizon to infinity. Its outer edge is a free magnetic surface. The solution does not reach the axis. It is the subject of a separate note.

Checks: `tube.radius`, `tube.verify`, `tube.tail_check`, `tube.causal`, `tube.maxwell`, `tube.maxwell-extremal`, and a second derivation in `tube.own-0.05`, `tube.own-0.3`, `tube.own-0.8`, `tube.own-0.95`, `tube.own-1`. The check `polar-tube` contains identities for a related construction near the axis.

## What is not claimed

- No field is constructed for √1155/34 < a ≤ 1 in the setting of Theorem 1. The limit of extremal spin is not treated. The Lean theorem about a = 1 only says that such a field would not be smooth.
- The theorems are about one family of fields. They do not say that every force-free field on a rotating black hole extracts energy.
- The Kerr metric is fixed. The back reaction of the field on it is neglected.
- Stability in time is not considered.
- The magnetic flux through the hemisphere is prescribed. How much flux an accreting black hole holds is a different question.
- The existence of the fields is not proved in Lean or another proof assistant. Both Lean theorems start from a field that exists.
