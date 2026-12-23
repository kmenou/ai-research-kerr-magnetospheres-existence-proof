#!/usr/bin/env python3
"""Make the data packages that are attached to a release: kerr-data-CHART.zip for each chart, and SHA256SUMS.

  pack.py SOURCE OUT [CHART ...]

SOURCE is the original research archive (a zip file) or a folder that contains stage3/data and so on, for example ../proof.
Every file is compared with MANIFEST.sha256 while it is copied.  Unpacking a package in the root folder of the repository puts
its files in place; `fetch.py` does the same and verifies them.  The date in the packages is fixed, so equal data give equal files.
"""
import sys, zipfile, hashlib
from pathlib import Path
from fetch import WANT, CHARTS, chart, digest, names
def main(a):
    if len(a) < 2: sys.exit(__doc__)
    src, out, pick = Path(a[0]), Path(a[1]), a[2:] or CHARTS; out.mkdir(parents=True, exist_ok=True); sums = {}
    if set(pick)-set(CHARTS): sys.exit(f'Charts are {" ".join(CHARTS)}.')
    z = zipfile.ZipFile(src) if src.is_file() else None; inside = names(z) if z else {}
    for c in pick:
        target = out/f'kerr-data-{c}.zip'
        with zipfile.ZipFile(target, 'w', zipfile.ZIP_DEFLATED, compresslevel=6) as p:
            for name in (n for n in WANT if chart(n) == c):
                h = hashlib.sha256(); info = zipfile.ZipInfo(f'proof/{name}', (2026, 12, 22, 0, 0, 0)); info.external_attr = 0o644 << 16
                info.compress_type = zipfile.ZIP_STORED if name.endswith(('.dat', '.bin')) else zipfile.ZIP_DEFLATED
                with (z.open(inside[name]) if z else open(src/name, 'rb')) as f, p.open(info, 'w', force_zip64=True) as g:
                    while b := f.read(1 << 22): h.update(b); g.write(b)
                if h.hexdigest() != WANT[name]: target.unlink(); sys.exit(f'{name} does not have the digest in MANIFEST.sha256; {target.name} was not made')
        sums[target.name] = digest(target); print(f'{target.stat().st_size/1e6:8.1f} MB  {target.name}', flush=True)
    f = out/'SHA256SUMS'; old = dict(reversed(l.split()) for l in f.read_text().splitlines()) if f.exists() else {}
    f.write_text(''.join(f'{h}  {n}\n' for n, h in sorted((old | sums).items())))
if __name__ == '__main__': main(sys.argv[1:])
