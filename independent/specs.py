"""Contour and energy constants of each chart, typed from the tables in the manuscript (not from the checker's source)."""
from fractions import Fraction as Fr
def two(a0, a1, i0, i1): return dict(o=([a0, a1], []), i=([i0, i1], []))
def six(o0, o1, i0, i1): return dict(o=(o0.split(), o1.split()), i=(i0.split(), i1.split()))
SPEC = {
 # sections "Two contour pairs", "An energy": j, tilt rows, floor, T_E = diag*diag(1-z,z)+extra*gamma^2, tau range, number of panels after merging
 '3': dict(rows={Fr(15, 16): two('1.55', '2', '2.65', '2.05'), Fr(27, 16): two('2.75', '1.10', '2.35', '-.30')},
           floor='.08', diag='.005', extra='.065', tmax=Fr(11, 128), pan=18),
 '4': dict(rows={Fr(7, 8): six('-1.516 3.224 4.046', '9.104 -10 -5.481', '3.436 5.679 -.223', '-10 -10 -10'),
                 Fr(11, 8): six('4.515 6.499 .428', '-10 -10 -10', '3.667 2.461 -3.022', '-10 -8.725 10')},
           floor='.048', diag='.005', extra='.065', tmax=Fr(5, 64), pan=18),
 '5': dict(rows={Fr(27, 32): six('.006 3.738 5.100', '2.932 -10 -10', '3.041 5.220 .181', '-10 -10 -10'),
                 Fr(19, 16): six('4.073 5.940 1.902', '-10 -10 -10', '3.315 3.031 1.005', '-10 -10 -10')},
           floor='.036', diag='.005', extra='.065', tmax=Fr(5, 64), pan=19),
 '6': dict(rows={Fr(5, 4): two('2.753', '.452', '3.128', '2.696'), Fr(9, 4): two('6.140', '-2.330', '2.850', '.546')},
           floor='.08', diag='.005', extra='.065', tmax=Fr(11, 128), pan=18),
 'A': dict(rows={Fr(5, 4): two('3.024', '-.188', '4.763', '2.836'), Fr(9, 4): two('5.244', '-2.244', '3.798', '1.282')},
           floor='.08', diag='.005', extra='.065', tmax=Fr(77, 1000), pan=18,
           comparison={Fr(5, 4): (Fr(33, 32), Fr(19, 16)), Fr(9, 4): (Fr(15, 8), Fr(5, 4))}),
 '10': dict(rows={Fr(27, 32): six('3.893 4.481 3.098 5.36', '-10 -10 -10 -10', '2.01 3.638 -10 5.13', '-5.741 7.198 6.696 10'),
                  Fr(9, 8): six('3.817 7.242 -1.851 7.609', '-10 -10 -10 -10', '1.316 3.235 -10 8.916', '-2.249 10 -10 10')},
            floor='.028', diag='.0025', extra='.038', tmax=Fr(5, 64), pan=20),
 '14': dict(rows={Fr(27, 32): six('5.741 4.484 13.931 -12.249 16 16 -16 -0.017 16', '-16 -16 -16 -16 -6.499 -16 -16 -16 -7.231',
                                  '1.316 2.833 -9.508 15.417 -16 -16 16 16 -11.726', '-1.97 5.021 16 16 -16 -16 16 16 16'),
                  Fr(9, 8): six('5.776 6.765 6.732 -4.802 16 3.748 -16 8.338 16', '-16 -16 -16 -16 7.005 -16 -16 -16 -16',
                                '0.902 2.215 -11.272 16 -16 -16 16 16 -14.684', '0.936 3.688 16 16 -16 8.501 16 16 16')},
            floor='.028', diag='.0025', extra='.038', tmax=Fr(5, 64), pan=20)}
def panel_y(ch, panel, Y):
    """physical y of the merged angular panels used in the box checks"""
    last = {'5': [(Fr(1, 2), Fr(13, 16)), (Fr(13, 16), Fr(1))],
            '10': [(Fr(1, 2), Fr(11, 16)), (Fr(11, 16), Fr(7, 8)), (Fr(7, 8), Fr(1))]}.get('10' if ch == '14' else ch, [(Fr(1, 2), Fr(1))])
    n = SPEC[ch]['pan']; k = n-len(last)
    if panel >= k: lo, hi = last[panel-k]
    else: hi = Fr(1, 2**(k-panel)); lo = Fr(0) if panel == 0 else hi/2
    return lo+(hi-lo)*(Y+1)/2
