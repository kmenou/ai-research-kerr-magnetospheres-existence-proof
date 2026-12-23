"""Compare files pair by pair: same.py NEW STORED [NEW STORED ...].  Ends with an error unless each pair is identical."""
import sys
from pathlib import Path
names = sys.argv[1:]
if not names or len(names) % 2: sys.exit(__doc__)
bad = 0
for new, old in zip(names[::2], names[1::2]):
    same = Path(new).read_bytes() == Path(old).read_bytes(); bad += not same
    print(Path(old).name, 'reproduced' if same else 'DIFFERS from the stored file')
sys.exit(1 if bad else 0)
