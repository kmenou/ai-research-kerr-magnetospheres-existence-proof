"""The list of finite checks: what each one runs, where, and what it needs.

A check is a dictionary with
  id       name used on the command line and in the records
  group    analysis | residual | boxes | identify | observe | spectrum | fluxtube | independent
  what     one line for the report
  runs     list of commands (each a list of words); several commands of one check may run at the same time
  cwd      folder below the repository root
  env      extra environment variables
  need     ids that must have passed before
  data     trial fields that must be present (see data/README.md)
  wide     True if the commands use all workers themselves, or are to be spread over them
  record   how the result is compared with records/: 'log', 'boxes', 'real', 'files' or None
The words {py}, {jobs}, {root}, {proof} and {work} are filled in by verify.py.
"""
MID = {  # one box chart each: spin interval in b = 4 Omega_H^2 (exact), nodes, ellipse, extra scripts
    '6':  dict(b=('3/73', '7/37'), nodes=116, rho='4.2', tests='hemisphere critical', identify='contact'),
    '3':  dict(b=('923/6323', '1917/4517'), nodes=108, rho='4.2', tests='walltrace capbounds hemisphere locus band budget critical', identify='contact link'),
    '4':  dict(b=('3/8', '5/8'), nodes=92, rho='5.3', tests='walltrace band critical', identify='contact link'),
    '5':  dict(b=('89/143', '89/113'), nodes=72, rho='8', tests='onset hemisphere band critical', identify='contact'),
    '10': dict(b=('273/349', '399/451'), nodes=70, rho='8', tests='hemisphere critical', identify='contact'),
    '14': dict(b=('22/25', '33/35'), nodes=70, rho='8.5', tests='hemisphere critical', identify='contact')}
SLOW = {  # slow-spin charts, d = sqrt(b) = 2 Omega_H = c (1+s x)/(1-s x), |x| <= 1
    'A': dict(c='9/160', s='4/7', nodes=146, rho='2.60'), 'B': dict(c='5/1088', s='6/11', nodes=106, rho='3.12'),
    'C': dict(c='37/100000', s='29/50', nodes=94, rho='3.04'), 'D': dict(c='29/1000000', s='14/25', nodes=88, rho='3.20'),
    'E': dict(c='27/10000000', s='27/50', nodes=86, rho='3.20'), 'F': dict(c='27/100000000', s='27/50', nodes=86, rho='3.20'),
    'G': dict(c='27/1000000000', s='27/50', nodes=86, rho='3.20'), 'H': dict(c='27/10000000000', s='27/50', nodes=84, rho='3.20'),
    'I': dict(c='43/100000000000', s='1/2', nodes=82, rho='3.20'), 'T': dict(c=None, s=None, nodes=30, rho=None)}
JOINS = [('contacts', 'A', '6', '.204'), ('contacts', 'B', 'A', '.0155'), ('longcontact', 'B', 'C', '.00136'), ('longcontact', 'C', 'D', '.0001'),
         ('longcontact', 'D', 'E', '.0000085'), ('longcontact', 'E', 'F', '.00000085'), ('longcontact', 'F', 'G', '.000000085'),
         ('longcontact', 'G', 'H', '.0000000085'), ('longcontact', 'H', 'I', '.00000000085'), ('longcontact', 'I', 'T', '.00000000015')]
CHARTS = list(MID)+list(SLOW)

def stage(c): return c if c in MID else '8' if c in 'AB' else '9'
def folder(c): return f'proof/stage{stage(c)}'
def datadir(c): return 'proof/stage7/calculator/data' if c == 'caps' else f'{folder(c)}/data' + ('' if c in MID else f'/{c}')
def datafile(c): return datadir(c)+('/table3.bin' if c == 'caps' else '/reference.dat')      # its presence shows that the data were fetched
def base(c):
    env = dict(OUTPUT='{work}/'+c, DATA='{root}/'+datadir(c))
    if c in SLOW: env['CHART'] = c
    return env

def everything():
    L = []
    def add(id, group, what, runs, cwd, env=None, need=(), data=(), wide=False, record='log'):
        L.append(dict(id=id, group=group, what=what, runs=[[str(w) for w in r] for r in runs], cwd=cwd, env=env or {}, need=list(need), data=list(data), wide=wide, record=record))
    P = lambda *w: ['{py}', '-u', *w]
    # ---- constants of the written argument
    add('constants', 'analysis', 'every scalar inequality of the constant chain, all charts (exact and ball arithmetic)', [P('constants.py')], 'independent')
    for s in ('3', '4', '5', '6', '8', '10', '14'):
        for f in ['borders', 'sensitivity']+(['trace_mass'] if s in ('10', '14') else []):
            add(f'{f}.{s}', 'analysis', f'coefficient and variation bounds, stage {s}', [P(f+'.py')], f'proof/stage{s}/analytic')
    add('horizon-factor', 'analysis', 'exact regression test of the magnetic divided difference', [P('tests/horizon_factor.py', f'stage{s}/geometry/shapes.hpp') for s in ('3', '4', '5', '6')], 'proof', record=None)
    # ---- uniform box checks that need no trial data: every spin 0 < d <= 1/64
    for m in ('-1', '0', '1', '2'):
        add(f'slow.boxes{m}', 'boxes', f'uniform slow-spin box check 0<d<=1/64, mode {m}', [['./uniform', m, lo, hi] for lo, hi in ((0, 256), (256, 512))], 'proof/stage8/uniform', record='log')
    add('slow.real', 'identify', 'uniform real comparison inequality for 0<d<=1/64', [['./every', 0, 256]], 'proof/stage8/real')
    # ---- one chart at a time
    for c in CHARTS:
        f = folder(c); e = base(c); d = MID.get(c) or SLOW[c]; pr = f+'/proof'
        if c not in ('T',) and stage(c) != '9' or c == 'C':
            add(f'{c}.kernel', 'residual', 'compiled integer kernel against ball arithmetic', [P('test_tensor.py')], pr, e, data=[c])
        add(f'{c}.mass', 'residual', 'coefficient masses of the trial field', [P('jobs.py', 'mass', '{jobs}')], pr, e, data=[c], wide=True, record='files')
        if c == 'T': add('T.final', 'residual', 'residual norms at all nodes and between them', [P('tip.py')], pr, e, need=['T.mass'], data=[c])
        else:
            add(f'{c}.nodes', 'residual', f'residual norms at {d["nodes"]} spin nodes', [P('jobs.py', 'nodes', '{jobs}', d['nodes'])], pr, e, need=[f'{c}.mass'], data=[c], wide=True, record='files')
            add(f'{c}.final', 'residual', 'residual norms for every spin of the chart, below the tolerance', [P('continuum.py', 'final', d['nodes'], d['rho'])], pr, e, need=[f'{c}.nodes'], data=[c])
        if c in MID or c == 'A':
            add(f'{c}.tables', 'boxes', 'enclosing tables of the trial field', [P('jobs.py', 'tables', '{jobs}')], pr, e, data=[c], wide=True, record=None)
            add(f'{c}.boxes', 'boxes', 'coercivity and geometry on every box (modes 0, 2, 1, -1)', [P('jobs.py', 'geos', '{jobs}', 64)], pr, e, need=[f'{c}.tables'], data=[c], wide=True, record='boxes')
            n = 13 if c == 'A' else 12
            add(f'{c}.real-tables', 'identify', 'tables for the real comparison', [P('rjets.py', 'make', j) for j in range(n)], pr, e, need=[f'{c}.mass'], data=[c], wide=True, record=None)
            real = [P('compare.py', lo) for lo in range(-1024, 1024, 64)] if c == 'A' else [P('reals.py', '{jobs}')]
            add(f'{c}.real', 'identify', 'real comparison inequality (local uniqueness)', real, 'proof/stage8/real' if c == 'A' else pr, e, need=[f'{c}.real-tables', f'{c}.tables'], data=[c], wide=True, record='real')
        if c in MID:
            for t in d['identify'].split(): add(f'{c}.{t}', 'identify', 'the neighbouring trial agrees at a common spin', [P(t+'.py')], pr, e, data=[c])
            for t in d['tests'].split():
                # the comparison theorem on charts 3 and 6 uses the axial values bounded by hemisphere.py
                add(f'{c}.{t}', 'identify' if t == 'hemisphere' and c in '36' else 'observe', {'critical': 'power, transitions and their derivatives', 'hemisphere': 'axial values, and the sign of Omega - Omega_H/2 on the trial'}.get(t, 'signs used in the rotation and power statements'), [P(t+'.py')], pr, e, need=[f'{c}.final'], data=[c])
            for t in ('turn', 'flux', 'focus', 'median'):
                if c in '3456' and not (t == 'turn' and c == '6'):
                    add(f'{c}.{t}', 'observe', dict(turn='order of the half-speed label', flux='flux and load derivatives', focus='concentration at fixed angle', median='half-power surface')[t], [P(f'../../stage7/rotation/{t}.py')], pr, e, need=[f'{c}.critical'], data=[c])
        else:
            add(f'{c}.spinbounds', 'observe', 'masses of the spin derivatives', [P('spinbounds.py')], pr, e, need=[f'{c}.mass'], data=[c])
            if c != 'A': add(f'{c}.jets', 'boxes', 'trial field inside the class of the uniform box check', [P('jetsreal.py')], pr, e, need=[f'{c}.mass'], data=[c])
            if c == 'B': add('B.radmass', 'boxes', 'radial masses on chart B', [P('radmass.py')], pr, e, need=['B.mass'], data=[c])
            if c in 'ABCDEFG':
                add(f'{c}.slope', 'observe', 'sign of the derivative of the normalised power', [P('slope.py', 64, 64)], 'proof/stage8/proof', e, need=[f'{c}.mass'], data=[c])
            if c in 'CDEFG': add(f'{c}.poleforce', 'observe', 'weighted sup norm of the residual', [P('poleforce.py')], pr, e, need=[f'{c}.final'], data=[c])
            if c != 'T':
                add(f'{c}.angular-table', 'spectrum', 'angular table for the exponents', [P('../../stage8/spectral/profile.py', '{work}/'+c+'/angular.tbl', 2048)], 'proof/stage8/proof', e, data=[c], record=None)
                add(f'{c}.angular', 'spectrum', 'angular coefficient close to its explicit form', [['./profile', '{work}/'+c+'/angular.tbl', 128]], 'proof/stage8/spectral', need=[f'{c}.angular-table'], data=[c])
    add('A.ratio', 'observe', 'lower bound of the inner slope on chart A', [P('ratio.py', 128, 128)], 'proof/stage8/proof', base('A'), need=['A.mass'], data=['A'])
    add('5.wall', 'observe', 'wall trace of chart 5', [['./wall', '{work}/5/D']], 'proof/stage5/geometry', need=['5.real-tables'], data=['5'])
    for s, x, y, d in JOINS:
        add(f'{x}{y}.join', 'identify', f'charts {x} and {y} agree at d={d}', [P(s+'.py', x, y, d)], 'proof/stage8/proof', dict(OUTPUT='{work}/join'), data=[x, y])
    for t, a in (('nearzero', [32]), ('dilog', [24]), ('risebounds', [])):
        add(f'slow.{t}', 'observe', 'first correction as d->0 and its remainder', [P(t+'.py', *a)], 'proof/stage8/proof', base('B'), data=['B'])
    add('slow.dilog-real', 'observe', 'comparison inequality with the smaller radius .005', [['./every', 0, 256]], 'proof/stage8/real', dict(DELT='.005', BOUND='.00390625'))
    # ---- power inside caps and below half speed, from compact tables of the trial fields of charts 3-6
    calc = 'proof/stage7/calculator'
    for c in '3456':
        add(f'{c}.power-series', 'observe', 'series of the normalised power in the spin', [P('../../stage7/calculator/export_power.py', '{work}/calc')], folder(c)+'/proof', base(c), need=[f'{c}.final'], data=[c])
        add(f'{c}.caps-table', 'observe', 'compact table against the trial field, every coefficient at four spins', [P('../../stage7/calculator/check_full.py')], folder(c)+'/proof', base(c), data=[c, 'caps'])
    add('caps.inputs', 'observe', 'stored power and half-power series are reproduced', [P('../../checks/same.py', *[w for c in '3456' for w in ('{work}/calc/'+f'power{c}.json', f'data/power{c}.json', '{work}/'+f'{c}/median{c}.json', f'data/median{c}.json')])],
        calc, need=[f'{c}.{t}' for c in '3456' for t in ('power-series', 'median')], data=list('3456'))
    add('caps', 'observe', 'spins at which the slower lines carry half the flux and half the power', [P('verify_caps.py')], calc, data=['caps'])
    add('caps.evaluator', 'observe', 'field evaluator: ends, joins, inversion, crossings and half-power surface', [P('test.py'), P('half_power.py', '--test')], calc, data=['caps'])
    # ---- outgoing exponents
    for s, cs in (('7', '6345'), ('10', ['10']), ('14', ['14'])):
        add(f'outer.march{s}', 'spectrum', 'radial comparison functions', [P('march.py', 4096, '{work}/BB'+s)], f'proof/stage{s}/spectral', record=None)
        for c in cs:
            add(f'{c}.weights', 'spectrum', 'angular weights at infinity', [P(f'../../stage{s}/spectral/weights.py', '{work}/W'+c, 8192)], folder(c)+'/proof', base(c), need=[f'{c}.final'], data=[c], record=None)
            add(f'{c}.outer', 'spectrum', 'outgoing exponents', [['./sturm', c, '{work}/W'+c, '{work}/BB'+s]], f'proof/stage{s}/spectral', need=[f'{c}.weights', f'outer.march{s}'], data=[c])
    add('slow.wall', 'spectrum', 'explicit eigenvalue brackets for slow spin', [P('wall.py')], 'proof/stage8/spectral')
    # ---- explicit flux tubes at every spin, 0 < a <= M
    for t in ('radius', 'verify', 'tail_check', 'causal', 'maxwell'):
        add(f'tube.{t}', 'fluxtube', 'explicit equatorial band for every 0<a<=M', [P(t+'.py')], 'proof/fluxtube')
    add('tube.maxwell-extremal', 'fluxtube', 'the same at a=M', [P('maxwell.py', '../examples/band-a100.json')], 'proof/fluxtube')
    for a in ('0.05', '0.3', '0.8', '0.95', '1'):
        add(f'tube.own-{a}', 'independent', f'second derivation of the band, a={a}', [P('band_check.py', a)], 'independent')
    add('polar-tube', 'fluxtube', 'identities used for the polar tubes', [P('identities.py')], 'proof/stage7/tubes')
    # ---- checks written separately from the original code
    add('own.reduction', 'independent', 'from the Kerr metric and Maxwell to the equation solved, exact rational arithmetic', [P('reduction.py')], 'independent')
    add('own.log-coefficient', 'independent', 'sixth-order logarithm of the power is (9-pi^2)/875', [P('log_coefficient.py')], 'independent')
    add('own.extremal', 'independent', 'formulas of the section on extremal spin', [P('extremal.py')], 'independent')
    for c in CHARTS:
        R = '{proof}'
        add(f'own.maxwell-{c}', 'independent', 'raw Maxwell equations and energy flux at random points', [P('maxwell.py', R, c, 11, 6, 6)], 'independent', data=[c], record=None)
        add(f'own.residual-{c}', 'independent', 'cleared polynomial equals the physical force', [P('compare_residual.py', R, c, 1, 12)], 'independent', data=[c], record=None)
        add(f'own.derivatives-{c}', 'independent', 'sampled partial derivatives against the tables', [P('derivative_tables.py', R, c, 1, 1, 60)], 'independent', data=[c], record=None)
        add(f'own.variations-{c}', 'independent', 'sampled second variation of the flux against the estimate in the text', [P('two_variations.py', R, c, 1, 1, 40)], 'independent', data=[c], record=None)
        add(f'own.axis-{c}', 'independent', 'rotation next to the axis against the expansion in the text', [P('axis_slope.py', R, c)], 'independent', data=[c], record=None)
        if c in MID or c == 'A':
            add(f'own.form-{c}', 'independent', 'second derivation of the central quadratic form, entry by entry', [P('compare_form.py', R, '{work}/'+c+'/G', './formpoint'+stage(c), c, 5, 1, 25)], 'independent', need=[f'{c}.tables'], data=[c], record=None)
        else:
            add(f'own.form-{c}', 'independent', 'second derivation of the central quadratic form is positive', [P('slow_pivots.py', R, c, 2, 2, 20)], 'independent', data=[c], record=None)
        if c in MID or c == 'A':
            add(f'own.real-{c}', 'independent', 'second derivation of the comparison inequality, entry by entry', [P('compare_real.py', R, c, 1, 3, 10, '../proof/stage'+('8' if c == 'A' else c)+'/real/positive', '{work}/'+c)], 'independent', need=[f'{c}.tables', f'{c}.real-tables'], data=[c], record=None)
        else:
            add(f'own.real-{c}', 'independent', 'second derivation of the comparison inequality is positive', [P('compare_real.py', R, c, 1, 3, 8)], 'independent', data=[c], record=None)
    ids = [x['id'] for x in L]; assert len(ids) == len(set(ids)), 'duplicate id'
    for x in L: assert set(x['need']) <= set(ids), x
    return L

# what has to be compiled: (folder, source, output, kind)
def programs():
    out = []
    for s in ('3', '4', '5', '6', '8', '10', '14'):
        out += [(f'proof/stage{s}/geometry', 'check.cpp', 'check', 'program'), (f'proof/stage{s}/real', 'positive.cpp', 'positive', 'program')]
        out += [('independent', 'formpoint.cpp', 'formpoint'+s, f'proof/stage{s}/geometry')]
    for s in ('3', '4', '5', '6', '8', '9', '10', '14'): out.append((f'proof/stage{s}/proof', 'tensor.cpp', 'kernel.so', 'library'))
    out += [('proof/stage5/geometry', 'wall.cpp', 'wall', 'program'), ('proof/stage8/uniform', 'uniform.cpp', 'uniform', 'program'),
            ('proof/stage8/real', 'every.cpp', 'every', 'program'), ('proof/stage8/spectral', 'profile.cpp', 'profile', 'program')]
    out += [(f'proof/stage{s}/spectral', 'sturm.cpp', 'sturm', 'program') for s in ('7', '10', '14')]
    return out

if __name__ == '__main__':
    for x in everything(): print(f"{x['id']:<22}{x['group']:<12}{x['what']}")
