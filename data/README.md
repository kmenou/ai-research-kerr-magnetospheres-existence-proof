# Data: the approximate solutions

The proof starts from explicit approximate solutions, called *trial fields* or *references* in the paper. There are sixteen of them, one for each *chart*, that is, each interval of spins. A trial field is one polynomial in the spin coordinate, the radial variable and the flux label, with integer coefficients divided by a power of two. The programs read these integers exactly.

The files are too large for the git repository (five of them exceed GitHub's limit of 100 MB per file). They are attached to [release v0.1](https://github.com/kmenou/ai-research-kerr-magnetospheres-existence-proof/releases/tag/v0.1), one package per chart. Only chart T is included here, so that `verify.py quick` has something to work on.

## Getting the data

Download the packages you need from the release page. For chart 3, for example:

```bash
curl -LO https://github.com/kmenou/ai-research-kerr-magnetospheres-existence-proof/releases/download/v0.1/kerr-data-3.zip
```

```bash
python data/fetch.py kerr-data-3.zip
```

The program unpacks the files into `proof/stage3/data` and compares their SHA-256 digests with `MANIFEST.sha256`. It also accepts several packages at once, and the original research archive. To verify the files that are already in place:

```bash
python data/fetch.py --check
```

## Charts

Here `M = 1`, `b = 4 Ω_H²`, `d = √b = a/r₊`, and `a = 2d/(1+d²)`. The ranges are exact. The spins are rounded.

| Chart | Folder in `proof/` | Range | Spin a/M | Package | Unpacked size |
|---|---|---|---|---|---|
| T | `stage9/data/T` | 0 < d ≤ 1.5·10⁻¹⁰ | 0 to 3.0·10⁻¹⁰ | in the repository | 0.8 MB |
| I | `stage9/data/I` | 43/(3·10¹¹) ≤ d ≤ 129/10¹¹ | 2.9·10⁻¹⁰ to 2.6·10⁻⁹ | `kerr-data-I.zip` | 26 MB |
| H | `stage9/data/H` | 621/(77·10¹⁰) ≤ d ≤ 2079/(23·10¹⁰) | 1.6·10⁻⁹ to 1.8·10⁻⁸ | `kerr-data-H.zip` | 28 MB |
| G | `stage9/data/G` | 621/(77·10⁹) ≤ d ≤ 2079/(23·10⁹) | 1.6·10⁻⁸ to 1.8·10⁻⁷ | `kerr-data-G.zip` | 28 MB |
| F | `stage9/data/F` | 621/(77·10⁸) ≤ d ≤ 2079/(23·10⁸) | 1.6·10⁻⁷ to 1.8·10⁻⁶ | `kerr-data-F.zip` | 28 MB |
| E | `stage9/data/E` | 621/(77·10⁷) ≤ d ≤ 2079/(23·10⁷) | 1.6·10⁻⁶ to 1.8·10⁻⁵ | `kerr-data-E.zip` | 28 MB |
| D | `stage9/data/D` | 319/(39·10⁶) ≤ d ≤ 1131/(11·10⁶) | 1.6·10⁻⁵ to 2.1·10⁻⁴ | `kerr-data-D.zip` | 55 MB |
| C | `stage9/data/C` | 777/(79·10⁵) ≤ d ≤ 2923/(21·10⁵) | 2.0·10⁻⁴ to 0.0028 | `kerr-data-C.zip` | 58 MB |
| B | `stage8/data/B` | 25/18496 ≤ d ≤ 1/64 | 0.0027 to 0.0312 | `kerr-data-B.zip` | 111 MB |
| A | `stage8/data/A` | 27/1760 ≤ d ≤ 33/160 | 0.0307 to 0.3957 | `kerr-data-A.zip` | 112 MB |
| 6 | `stage6/data` | 3/73 ≤ b ≤ 7/37 | 0.3894 to 0.7315 | `kerr-data-6.zip` | 136 MB |
| 3 | `stage3/data` | 923/6323 ≤ b ≤ 1917/4517 | 0.6668 to 0.9147 | `kerr-data-3.zip` | 132 MB |
| 4 | `stage4/data` | 3/8 ≤ b ≤ 5/8 | 0.8907 to 0.9730 | `kerr-data-4.zip` | 109 MB |
| 5 | `stage5/data` | 89/143 ≤ b ≤ 89/113 | 0.9725 to 0.9929 | `kerr-data-5.zip` | 90 MB |
| 10 | `stage10/data` | 273/349 ≤ b ≤ 399/451 | 0.9925 to 0.9981 | `kerr-data-10.zip` | 78 MB |
| 14 | `stage14/data` | 22/25 ≤ b ≤ 33/35 | 0.9980 to 0.99957 | `kerr-data-14.zip` | 118 MB |
| caps | `stage7/calculator/data` | charts 3 to 6 | 0.3894 to 0.9929 | `kerr-data-caps.zip` | 25 MB |

Consecutive ranges overlap, and together they cover 0 < b ≤ 33/35. The numbers of the charts are historical and carry no meaning. All packages together have about 1.13 GB.

The tables of `caps` are compressed versions of charts 3 to 6 with their own error bounds. They are used only for the statements on the power carried inside a cap (Theorem `fractions`, see `CLAIMS.md`).

## Format

A trial field consists of two files.

- `reference.json` gives the dimensions, the polynomial degrees on the angular panels, the number of bits, the position of each block and the SHA-256 digest of the second file.
- `reference.dat` holds the integers. Each block is a zlib stream with the rows of one angular panel. The exact convention is in the section "The reference and its polynomial residual" of the paper. It is implemented in `proof/stage*/proof/source.py` and, separately and from the description in the paper alone, in `independent/trial.py`.

Charts 3 to 6 have further files, `M0.json`, `H40.json` and `H625.json`. Each is an approximate solution at a single spin, through which two neighboring charts are compared.

## Making the packages

```bash
python data/pack.py proof packages
```

The first argument can also be the original research archive. The packages have a fixed date inside, so equal data give identical files. `packages/SHA256SUMS` lists their digests.

## License

The data are available under [Creative Commons Attribution 4.0](../LICENSE-CC-BY-4.0).
