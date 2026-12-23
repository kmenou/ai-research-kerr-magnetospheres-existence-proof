#!/usr/bin/env python3
"""Put the trial fields where the checks expect them (proof/stage*/data) and verify their SHA-256 digests.

  fetch.py FILE.zip [FILE.zip ...] [CHART ...]    extract from the data packages kerr-data-*.zip, or from the original
                                                  research archive (default: every wanted file that the zip files contain)
  fetch.py --check                                verify the files already in place
Charts are 3 4 5 6 10 14 (middle and high spin) and A B C D E F G H I T (slow spin); 'caps' stands for the compact tables
used for the power inside caps.  See README.md for ranges and sizes.
"""
import sys, zipfile, hashlib
from pathlib import Path
HERE = Path(__file__).resolve().parent; PROOF = HERE.parent/'proof'
WANT = dict(reversed(l.split()) for l in (HERE/'MANIFEST.sha256').read_text().splitlines())
def chart(name):
    """the chart a file of the manifest belongs to"""
    s, _, *r = name.split('/'); return 'caps' if s == 'stage7' else r[0] if s in ('stage8', 'stage9') else s.removeprefix('stage')
CHARTS = sorted({chart(n) for n in WANT})
def digest(f):
    h = hashlib.sha256()
    with open(f, 'rb') as g:
        while b := g.read(1 << 22): h.update(b)
    return h.hexdigest()
def names(z):
    """wanted file -> its name in the zip file; the first folder of the zip file is ignored"""
    return {n.split('/', 1)[1]: n for n in z.namelist() if '/' in n and n.split('/', 1)[1] in WANT}
def main(a):
    if not a: sys.exit(__doc__)
    if a[0] != '--check':
        zips = [x for x in a if x.endswith('.zip')]; pick = set(a)-set(zips)
        if not zips: sys.exit('Give at least one zip file.')
        if pick-set(CHARTS): sys.exit(f'Unknown chart {sorted(pick-set(CHARTS))[0]}; charts are {" ".join(CHARTS)}.')
        found = set()
        for path in zips:
            with zipfile.ZipFile(path) as z:
                for name, inside in names(z).items():
                    if pick and chart(name) not in pick: continue
                    found.add(chart(name)); f = PROOF/name; f.parent.mkdir(parents=True, exist_ok=True)
                    if f.exists() and digest(f) == WANT[name]: continue
                    with z.open(inside) as src, open(f, 'wb') as out:
                        while b := src.read(1 << 22): out.write(b)
                    print('extracted', name)
        if pick-found or not found: sys.exit(f'Not in the given zip files: {" ".join(sorted(pick-found)) or "any wanted file"}')
    bad = have = 0
    for name, w in WANT.items():
        f = PROOF/name
        if f.exists():
            ok = digest(f) == w; have += ok; bad += not ok
            if not ok: print('WRONG DIGEST', name)
    print(f'{have} of {len(WANT)} files present and correct, {bad} wrong'); return bad
if __name__ == '__main__': sys.exit(1 if main(sys.argv[1:]) else 0)
