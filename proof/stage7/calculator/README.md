# Finite-spin Kerr field calculator

The small package evaluates the signed northern reference branch in *Power and polar rotation at finite spin*. It uses compressed coefficients and interval arithmetic. Its enclosures rely on the proposed continuum proof and error bounds in the paper. Consistency tests are separate from those arguments.

Use Python 3.11 or later with NumPy and python-flint. Testing used Python 3.12 and python-flint 0.9.

```bash
python -m pip install numpy python-flint
python kerr.py --a .90 --r 2 --p 1/2 --crossings
python kerr.py --a .98 --r 1.6 --t .3
python kerr.py --b 89/113 --r horizon --p .8
python kerr.py --b 3/73 --r infinity --p .25
python test.py
```

The input spin a is dimensionless and positive. The exact alternative is b = 4 Ω_H² between 3/73 and 89/113 inclusive. The spin range is about 0.389438120709 to 0.992916782459. Avoid rounding past the ends. Inputs can be fractions or decimal strings. Use `horizon` for the future horizon, `infinity` for the outgoing end. For numerical radii the coordinate is Boyer–Lindquist r in units of the mass. The default is r = 2. Use `--p` to supply a magnetic label, or `--t` to supply 1 − cos θ and solve for the flux. Use `--crossings` with a positive label to enclose the two light radii. A spin argument alone gives the global observables.

Flux through the northern cap is 2πp. The sign convention for I is 2πH_pol. Energy extraction has dP_N/dp = −Ω I. P_N is the total northern power for label one at the wall. Both angular profiles at the radial ends are solved for. A density or power at a specified radius should be interpreted in the units and coordinate convention of the paper. The invariant is magnetic minus electric field strength squared. Its bound may widen near the radial ends due to cancellation. It and the fixed-angle radial derivative p_r are omitted exactly at either limiting radius. All numerical intervals are outward enclosures. Quantities may have correlated errors.

For instance,

```python
from kerr import Solution
s = Solution(a=".90")
line = s.line("1/2")
print(s.global_values())
print(line.loads(), line.point("2"), line.crossings())
print(s.invert("2", ".432"))
```

The code solves the increasing inverse boundary problem in the paper. It does not extrapolate beyond its four spin intervals. The distinct axial tube solutions are in the separate analytic manuscript.

## How the error bounds work

* Each table contains ordinary first-kind Chebyshev coefficients in the local spin, angular and radial variables of the reference. For fixed spin and radial mode, solve for the two omitted coefficients of each angular parity from endpoint values and first derivative moments. The left and right binary64 scale factors are exact dyadic inputs. The moment equations and rounding use Python integers and rational arithmetic in `reduce_data.py`. Check the input digests against the manuscript. The compact tables round the resulting coefficients to multiples of 2⁻⁹⁶ with error at most 2⁻⁹⁷ each.
* Each spin factor is quantized with a checked absolute error less than 2⁻¹²⁷. The reduced coefficients have absolute value below 2¹⁵ by a checked integer range. The contraction uses exact integer products and sums. Since there are at most 96 spin coefficients, the error in each contracted coefficient is less than 10⁻²⁷. All remaining operations on field data use Arb. The table carries at most 83 angular and 282 radial entries per spin slice, including the separate outer trace. On [−1,1], |T_j| ≤ 1 and |T'_j| ≤ j². Thus 3 × 10⁻²³ suffices for the field factor F at the trial, including the b and X² multipliers of modulus at most one. The scaled angular derivative multiplier y/(r−l) in the angular polynomial is at most 6, where l,r are panel endpoints. A total error of 1.5 × 10⁻¹⁸ suffices for w_t using 1 + 6 × 82². The radial combination 2V + v V_v/8 costs at most 2 + 280²/4 in multiplier, so its allowance of 2 × 10⁻¹⁸ suffices as well.
* The proof gives |D−D_trial| ≤ 8M and |q−q_trial| ≤ M y^(1/4) everywhere including end slopes, with M specific to each instance. Here D is the inverse angular coordinate, q its derivative in log p, y = √p. Since d log(t)/dD = (2−t)/h ≤ 4 on the physical hemisphere, multiplication by exp([−32M,32M]) encloses t/p, including the limiting axis. For the trial path from trial to exact t, the same bound holds since h ≥ 1/2 and t is nonnegative. Use the exact wall and axis relations at the endpoints. For the unscaled radial derivative of D, a radius 0.005 disk about every real radial strip coordinate is inside the analytic domain of the error, by the minimum height 11/65 times 3/64 and the wider bounds on the other intervals. Cauchy therefore costs at most 8M/0.005. The combination C follows by the identity C = D′ − β′(1−t), where prime denotes differentiation in the strip coordinate.
* The power and polar data are short spin series directly exported from the Arb quadrature and derivative checks of the full archive. Coefficients are quantized to 128 fractional bits with error below 2⁻¹²⁷ per coefficient. There are at most 100 entries per series. The export checks an additional approximation tail below 10⁻²⁶ for normalized power and 10⁻²² for its derivative and the polar coefficient. The code adds the larger field-to-trial error allowances from each section, enlarged to include these two sources of error. It uses the exact relation between the local spin variable, b and a to report dP_N/da.
* Inverting the angle uses monotonicity and strict interval signs. For each light radius, the corotation point a/(r²+a²) = Ω lies between the two simple roots. The program checks a separating positive sign there and a negative sign at a finite large radius. It keeps both bracketing signs, leaving the interval wider if needed. A strictly positive physical invariant or a unique crossing can be established by the paper even if direct evaluation of a nearly vanishing difference has low precision.

## Rebuilding

The standalone evaluator needs `kerr.py`, `hashes.json`, and `data` only. In the full archive run `bash stage7/calculator/rebuild.sh` after compiling the stage kernels. The rebuild uses SciPy as well as the packages above. It checks all conventional coefficients at four spins per instance against the original high-precision conversion, repeats the power interpolation, updates the integrity list, then tests the resulting fields. Different zlib versions can compress the same content to different bytes.


## Power inside caps and the half-speed transition

Run `caps.py` next to `kerr.py` with the same environment. The calculation uses the proposed results of the sections on motion of the half-speed line, flux through fixed caps and power fractions. Positive signs in interval comparisons are strict.

```bash
python caps.py --a .98
python caps.py --transition 1/2
python caps.py --a .98 --p .5
python caps.py --a .98 --t 1/8 --end horizon
python caps.py --a .98 --t 1/8 --end infinity
python verify_caps.py
```

With spin alone it returns the flux fraction, power and fraction of power carried by the lines below half the horizon rate, including the clamped limits of 0 and 1. With `--transition P` it encloses the spin where line P reaches half the horizon speed. P equal to zero denotes the limiting onset, since the axial speed ratio itself is always one half. With `--p` or `--t` the power is integrated from the pole out to the specified label or angle. Angles use t = 1 − cos θ. A constant-angle cut generally selects different labels at the two ends.

For programmatic use the functions `boundary`, `transition` and `cap` return a pair of rational bounds. `cap_power` takes such a pair together with an instance of `Solution`. `luminosity` takes a single rational upper label. The first call loads and contracts the relevant angular tables. Later calls can reuse the contracted traces and quadratures.

The code first sums the integer radial coefficients for the horizon, or keeps the constant outer column for infinity. It evaluates the two angular polynomials and their exact polynomial derivatives in Arb. The compressed coefficient allowances are the same as for `kerr.py`. Positive Gauss quadrature estimates the integral on each label panel in the square root of flux. Orders were checked on the original tables by `stage7/rotation/flux.py`. Restriction to a subpanel preserves the analytic ellipse bound. For a cap of upper label p the normalized integration allowance is 10⁻³³ √p and the continuum correction allowance is 10⁻²³ p^(5/4), as derived in the paper. These are additional to the coefficient allowances and actual interval radii.

Each bisection step only changes endpoints on a strict sign. For very small flux the spin enclosure may be wide because the rates become indistinguishable from half speed. The script `verify_caps.py` checks the compressed traces against the full evaluator, the total integrals against the independently tabulated power, some angle inversions, the transition at p = 1/2, and signs bracketing the spin at which half the power is on the slower lines.


## Half-power surface

```bash
python half_power.py --a .90
python half_power.py --b 89/113
python half_power.py --test
```

This evaluator returns the magnetic label inside which half the northern power is extracted and the two corresponding angular positions. The angles are in degrees from the north pole. The series are ordinary Chebyshev polynomials of degree at most 127 in the local spin coordinate. The three columns are the label, the outer t and the horizon t, with integer coefficients scaled by 2⁻¹²⁰. The uniform error allowance of 10⁻²¹ per column includes the reference and continuum errors proved in the section “Two distinct maxima for the half-power surface.” The smaller error in this specialized evaluator comes from integrating the slope error from the wall before bounding the median location. The general calculator uses global sup bounds.

The computation in `stage7/rotation/median.py` uses the original arrays and the exported normalized power series. It checks the spin ellipse, analytic continuation around the median, the restricted Gauss quadrature, interpolation bounds and the two global maximum enclosures before writing each table. The companion atlas obtains its opening angles by separate integral bisections.

