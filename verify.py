#!/usr/bin/env python3
"""Build and run the finite checks behind the theorems (see CLAIMS.md for what each one supports).

  verify.py build                     compile the C++ programs and the integer kernels
  verify.py list [WORD...]            show the checks (id, group, description)
  verify.py quick                     everything that needs no trial data, plus chart T, whose data are in the repository
  verify.py chart 3 [14 A ...]        everything for the named charts, including the joins between them
  verify.py chart 3 4 5 6 caps        the same with the power inside caps (needs the compact tables, see data/README.md)
  verify.py existence                 all checks behind the existence and local uniqueness theorems, all sixteen charts
  verify.py all                       every check
  verify.py run ID...                 the named checks and whatever they need

  -j N        number of worker processes (default: number of cores less one)
  --work DIR  where results go (default: ./work); finished checks found there are not repeated unless --again is given
  --keep      do not stop scheduling new checks after a failure

A check passes only if every command ends with exit status 0 and, for box checks, every tile is present with no failed box.
Results are then compared with records/ (see records/README.md).  A difference is reported separately: it is not a failure of
the inequality, but it should be understood.  Exit status: 0 if all selected checks pass, 1 otherwise.
"""
import sys, os, re, json, time, shutil, hashlib, argparse, platform, resource, subprocess, threading
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
sys.dont_write_bytecode = True
from checks import everything, programs, CHARTS, datadir, datafile
ROOT = Path(__file__).resolve().parent; PROOF = ROOT/'proof'; REC = ROOT/'records'
if sys.flags.optimize or os.environ.get('PYTHONOPTIMIZE'): sys.exit('Run Python without -O: the checks are assertions.')

# ------------------------------------------------------------------ building
def compiler():
    """a C++20 compiler that can link GMP; the environment variables CXX, GMP_PREFIX and CXXFLAGS take precedence"""
    test = ROOT/'work'/'build-test'; test.mkdir(parents=True, exist_ok=True); (test/'t.cpp').write_text('#include <gmp.h>\n#include <bit>\nint main(){mpz_t a;mpz_init_set_ui(a,7);return std::popcount(mpz_get_ui(a))-3;}\n')
    prefixes = [os.environ['GMP_PREFIX']] if 'GMP_PREFIX' in os.environ else ['', '/opt/homebrew/opt/gmp', '/usr/local/opt/gmp', '/opt/local']
    names = [os.environ['CXX'].split()] if 'CXX' in os.environ else [['g++'], ['c++'], ['clang++']]
    clt = Path('/Library/Developer/CommandLineTools')
    if 'CXX' not in os.environ and (clt/'usr/bin/clang++').exists():
        sdks = sorted((clt/'SDKs').glob('MacOSX*.sdk'), key=lambda p: [int(x) for x in re.findall(r'\d+', p.name)] or [0])
        names += [[str(clt/'usr/bin/clang++'), '-isysroot', str(s)] for s in reversed(sdks)]
    for cxx in names:
        if not shutil.which(cxx[0]): continue
        for p in prefixes:
            inc = [f'-I{p}/include', f'-L{p}/lib'] if p else []
            r = subprocess.run([*cxx, '-std=c++20', *inc, str(test/'t.cpp'), '-lgmp', '-o', str(test/'t')], capture_output=True, text=True)
            if r.returncode == 0 and subprocess.run([str(test/'t')]).returncode == 0: return cxx, inc
    sys.exit('No C++20 compiler with GMP was found. Install g++ or clang++ and the GMP headers, or set CXX and GMP_PREFIX.')
def build(jobs):
    cxx, inc = compiler(); apple = sys.platform == 'darwin' and platform.machine() == 'arm64'
    extra = os.environ.get('CXXFLAGS', '').split()
    # contraction off and no fast math: the box arithmetic relies on individually rounded operations
    common = [*cxx, '-std=c++20', '-O3', '-ffp-contract=off', '-fno-fast-math', '-Wno-unknown-pragmas', '-Wno-misleading-indentation', f'-I{PROOF}/compat', *extra]
    native = '-mcpu=native' if platform.machine() in ('arm64', 'aarch64') else '-march=native'
    for s in ('3', '4', '5', '6', '8', '10', '14'):
        subprocess.run([sys.executable, '-B', 'build_jet.py'], cwd=PROOF/f'stage{s}/real', check=True)
    def one(p):
        where, src, out, kind = p; cwd = ROOT/where
        if kind == 'library': cmd = [*common, native, '-fPIC', '-shared', *inc, src, '-lgmp', '-o', out]
        elif kind == 'program':
            arch = [native]
            if out == 'sturm' and apple: arch = ['-arch', 'x86_64', '-march=x86-64-v2']      # needs 80-bit long double; runs under Rosetta 2
            cmd = [*common, *arch, src, '-o', out]
        else: cmd = [*common, native, f'-I{ROOT/kind}', src, '-o', out]
        r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True); return where, out, r.returncode, r.stderr
    bad = 0
    with ThreadPoolExecutor(jobs) as ex:
        for where, out, code, err in ex.map(one, programs()):
            print(f'{"built " if not code else "FAILED"} {where}/{out}'); bad += code != 0
            if code: print(err[-1500:])
    print('compiler:', ' '.join(cxx)); return bad

# ------------------------------------------------------------------ results and their comparison with the records
VOLATILE = [re.compile(r'\b(elapsed|time|total)(\s+)[0-9]+\.[0-9e+-]+\s*$'), re.compile(r'\b(elapsed|time)(\s+)[0-9.e+-]+')]
def clean(text, last=False):
    """drop timings, working paths and, where it is a stopwatch column, the last number of each line"""
    out = []
    for l in text.replace(str(ROOT), '').splitlines():
        for v in VOLATILE: l = v.sub(r'\1', l)
        if last: l = re.sub(r'^(\S+ .*) [0-9]+\.?[0-9]*$', r'\1', l)
        out.append(l.rstrip())
    return '\n'.join(out).strip()+'\n'
TILE = re.compile(r'spin (\S+) (\S+) mode (\S+) panels (\d+) (\d+) total (\d+) leaves (\d+) lower (\S+) time \S+ failed (\d+)')
REAL = re.compile(r'total (\d+) accepted (\d+) low (\S+) failed (\d+)')
def tiles(work, kind):
    """one row per tile, read from the logs of this run; complains about missing tiles"""
    rows = []; bad = []
    if kind == 'boxes':
        for m in (-1, 0, 1, 2):
            for lo in range(-1024, 1024, 64):
                f = work/f'geo{m}_{lo}_{lo+64}.log'; g = TILE.search(f.read_text()) if f.exists() else None
                if not g or g.group(9) != '0' or int(g.group(7)) <= 0 or float(g.group(8)) <= 0: bad.append(f.name)
                else: rows.append('\t'.join((str(m), str(lo), str(lo+64), g.group(6), g.group(7), g.group(8))))
        head = 'mode\tspin_lo\tspin_hi\tboxes\taccepted\tlowest'
    else:
        for lo in range(-1024, 1024, 64):
            fs = sorted(work.glob(f'real_{lo}_{lo+64}*.log')); g = REAL.search(fs[-1].read_text()) if fs else None
            if not g or g.group(4) != '0' or float(g.group(3)) <= 0: bad.append(f'real {lo}')
            else: rows.append('\t'.join((str(lo), str(lo+64), g.group(1), g.group(2), g.group(3))))
        head = 'spin_lo\tspin_hi\tboxes\taccepted\tlowest'
    return head+'\n'+'\n'.join(rows)+'\n', bad
def digests(work, pattern):
    return ''.join(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.name}\n' for f in sorted(work.glob(pattern)))
NUMBER = re.compile(r'(?<![\w.])[-+]?\d+(?:\.\d*)?(?:[eE][-+]?\d+)?(?![\w.])')
def compare(new, old):
    """same | rounding (all numbers agree to a relative 1e-12, all other text is the same) | differs"""
    if new == old: return 'same'
    if NUMBER.split(new) != NUMBER.split(old): return 'differs'
    close = lambda u, v: u == v or abs(float(u)-float(v)) <= 1e-12*max(abs(float(u)), abs(float(v)))
    return 'rounding' if all(map(close, NUMBER.findall(new), NUMBER.findall(old))) else 'differs'
def record_name(c):
    ch = c['id'].split('.')[0]
    if c['record'] in ('boxes', 'real'): return f"{c['record']}/{ch}.tsv"
    return f"files/{c['id']}.sha256" if c['record'] == 'files' else f"logs/{c['id']}.log" if c['record'] == 'log' else None
def result(c, work):
    """(text of this run, list of defects)"""
    ch = c['id'].split('.')[0]
    if c['record'] in ('boxes', 'real'): return tiles(work/ch, c['record'])
    if c['record'] == 'files':
        kind = c['id'].split('.')[1]; text = digests(work/ch, 'coeff*.json' if kind == 'mass' else 'n[0-9]*_*.json'); return text, [] if text else ['no output files']
    if c['record'] == 'log':
        return clean('\n'.join((work/'log'/f"{c['id']}.{i}.log").read_text() for i in range(len(c['runs']))), last=c['id'].split('.')[-1] in ('jets', 'radmass', 'join')), []
    return '', []
def against_record(c, work):
    """compare the text kept from a run in work/records with the stored record"""
    new, old = work/'records'/record_name(c), REC/record_name(c)
    return compare(new.read_text(), old.read_text()) if new.exists() and old.exists() else 'no record'

# ------------------------------------------------------------------ running
class Runner:
    def __init__(s, checks, work, jobs, keep, again):
        s.checks = checks; s.work = work; s.jobs = jobs; s.keep = keep; s.again = again; s.free = jobs; s.cond = threading.Condition(); s.done = {}; s.active = {}; s.stop = False
        (work/'log').mkdir(parents=True, exist_ok=True); s.t0 = time.time(); s.state = work/'state.json'
        s.old = json.loads(s.state.read_text()) if s.state.exists() else {}
        if again: s.old = {i: r for i, r in s.old.items() if i not in {c['id'] for c in checks}}      # the results of all other checks stay
        s.env = {k: v for k, v in os.environ.items() if k not in ('PYTHONOPTIMIZE', 'AV', 'BV', 'AY', 'AW', 'BOUND', 'LOSS', 'MULT', 'DELD', 'DELT', 'DELE', 'CHART', 'DATA', 'OUTPUT', 'PROGRESS', 'DEBUG', 'DEPTH')}
        s.env |= dict(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', VECLIB_MAXIMUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1', OMP_STACKSIZE='32M')
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK); want = 65520*1024
        try: resource.setrlimit(resource.RLIMIT_STACK, (want if hard == resource.RLIM_INFINITY else min(want, hard), hard))
        except (ValueError, OSError): pass
    def fill(s, w): return w.replace('{py}', sys.executable).replace('{jobs}', str(s.jobs)).replace('{root}', str(ROOT)).replace('{proof}', str(PROOF)).replace('{work}', str(s.work))
    def take(s, n):
        with s.cond:
            while s.free < n: s.cond.wait()
            s.free -= n
    def give(s, n):
        with s.cond: s.free += n; s.cond.notify_all()
    def command(s, c, i, own):
        """one command; `own` tells whether this command has to reserve a worker for itself"""
        env = s.env | {k: s.fill(v) for k, v in c['env'].items()}
        if 'OUTPUT' in env: Path(env['OUTPUT']).mkdir(parents=True, exist_ok=True)
        if own: s.take(1)
        s.active.setdefault(c['id'], time.time())
        try:
            with open(s.work/'log'/f"{c['id']}.{i}.log", 'w') as f:
                return subprocess.run([s.fill(w) for w in c['runs'][i]], cwd=ROOT/c['cwd'], env=env, stdout=f, stderr=subprocess.STDOUT).returncode
        except OSError as e: return f'not started: {e.strerror}'
        finally:
            if own: s.give(1)
    def check(s, c):
        old = s.old.get(c['id'])
        if old and old['status'] == 'pass': return dict(old, reused=True, **(dict(record=against_record(c, s.work)) if c['record'] else {}))
        whole = c['wide'] and len(c['runs']) == 1                              # a command that starts its own workers
        if whole: s.take(s.jobs)                                               # otherwise each command waits for one worker
        try:
            with ThreadPoolExecutor(s.jobs) as ex: codes = list(ex.map(lambda i: s.command(c, i, not whole), range(len(c['runs']))))
        finally:
            if whole: s.give(s.jobs)
        t = s.active.pop(c['id'])
        r = dict(status='pass' if not any(codes) else 'fail', seconds=round(time.time()-t, 1), codes=[x for x in codes if x])
        if r['status'] == 'pass' and c['record']:
            text, bad = result(c, s.work)
            if bad: r.update(status='fail', codes=[f'{len(bad)} tiles missing or failed, e.g. {bad[0]}'])
            else:
                new = s.work/'records'/record_name(c); new.parent.mkdir(parents=True, exist_ok=True); new.write_text(text)
                r['record'] = against_record(c, s.work)
        return r
    def run(s):
        todo = {c['id']: c for c in s.checks}; running = {}
        with ThreadPoolExecutor(4*s.jobs+8) as ex:
            while todo or running:
                for id, c in list(todo.items()):
                    lost = [n for n in c['need'] if n in s.done and s.done[n]['status'] != 'pass']; gone = [d for d in c['data'] if not (ROOT/datafile(d)).exists()]
                    if lost or gone or (s.stop and not s.keep):
                        s.done[id] = dict(status='skipped', codes=[f'needs {lost[0]}' if lost else f'no data in {datadir(gone[0])}' if gone else 'stopped after a failure']); s.report(id, c); del todo[id]
                    elif all(n in s.done for n in c['need']): running[ex.submit(s.check, c)] = id; del todo[id]
                if not running: continue
                ended = wait(running, timeout=60, return_when=FIRST_COMPLETED)[0]
                if not ended: print(f"{time.time()-s.t0:7.0f}s  ...     working on {', '.join(sorted(s.active)[:6])}{' and others' if len(s.active) > 6 else ''}; {len(s.done)} of {len(s.checks)} done", flush=True)
                for f in ended:
                    id = running.pop(f); s.done[id] = f.result(); s.stop |= s.done[id]['status'] == 'fail'; s.report(id, next(c for c in s.checks if c['id'] == id))
                    s.state.write_text(json.dumps(s.old | s.done, indent=1))
    def report(s, id, c):
        r = s.done[id]; note = r.get('record') or ''; note = {'same': 'agrees with the record', 'rounding': 'agrees with the record to 12 digits', 'differs': 'DIFFERS FROM THE RECORD'}.get(note, note)
        print(f"{time.time()-s.t0:7.0f}s  {r['status'].upper():<8}{id:<22}{r.get('seconds', 0):>7.1f}s  {'(done before) ' if r.get('reused') else ''}{note}{' '.join(map(str, r['codes']))}", flush=True)

def choose(a, L):
    by = {c['id']: c for c in L}
    if a.action == 'all': pick = set(by)
    elif a.action == 'quick': pick = {c['id'] for c in L if set(c['data']) <= {'T'} and c['record'] is not None or c['id'] in ('horizon-factor',)}
    elif a.action == 'existence': pick = {c['id'] for c in L if c['group'] in ('analysis', 'residual', 'boxes', 'identify')}
    elif a.action == 'chart':
        bad = set(a.names)-set(CHARTS)-{'caps'}
        if bad or not a.names: sys.exit(f'Charts are {" ".join(CHARTS)}; "caps" adds the power inside caps.')
        pick = {c['id'] for c in L if c['data'] and set(c['data']) <= set(a.names)}
    else:
        if set(a.names)-set(by): sys.exit(f'Unknown check: {sorted(set(a.names)-set(by))[0]}. See "verify.py list".')
        pick = set(a.names)
    while True:
        more = {n for i in pick for n in by[i]['need']}-pick
        if not more: break
        pick |= more
    if a.action == 'quick': pick = {i for i in pick if set(by[i]['data']) <= {'T'}}
    return [c for c in L if c['id'] in pick]
def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('action', choices=['build', 'list', 'quick', 'chart', 'existence', 'all', 'run']); p.add_argument('names', nargs='*')
    p.add_argument('-j', type=int, default=max(1, (os.cpu_count() or 2)-1)); p.add_argument('--work', default=str(ROOT/'work')); p.add_argument('--keep', action='store_true'); p.add_argument('--again', action='store_true')
    a = p.parse_args(); L = everything()
    if a.action == 'build': sys.exit(1 if build(a.j) else 0)
    if a.action == 'list':
        for c in L:
            line = f"{c['id']:<22}{c['group']:<12}{c['what']}"
            if all(w in line for w in a.names): print(line)
        return
    L = choose(a, L); missing = [f'{w}/{o}' for w, _, o, _ in programs() if not (ROOT/w/o).exists()]
    if missing: sys.exit(f'{len(missing)} programs are not built. Run "python verify.py build" first.')
    work = Path(a.work).resolve(); r = Runner(L, work, a.j, a.keep, a.again)
    print(f'{len(L)} checks, {a.j} workers, results in {work}'); r.run()
    n = lambda st: sum(x['status'] == st for x in r.done.values()); d = [i for i, x in r.done.items() if x.get('record') == 'differs']
    print(f"\n{n('pass')} passed, {n('fail')} failed, {n('skipped')} skipped; {sum(x.get('record') in ('same', 'rounding') for x in r.done.values())} agree with the stored record, {len(d)} differ from it{': '+' '.join(d) if d else ''}")
    (work/'report.json').write_text(json.dumps(dict(python=sys.version, machine=platform.platform(), date=time.strftime('%Y-%m-%d %H:%M'), action=[a.action, *a.names], checks=r.done), indent=1))
    sys.exit(0 if n('pass') == len(L) else 1)
if __name__ == '__main__': main()
