"""Compare the auditor's ordered-run formula with the frozen append-bit DP cell by cell."""
from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
from pathlib import Path
import runpy,sys
from runs import cycles
with redirect_stdout(StringIO()):
    dp = dict(runpy.run_path(sys.argv[1])['types'])
d=cycles(64)
assert d==dp and len(d)==4034
encoded=''.join(','.join(map(str,k+tuple(v)))+'\n' for k,v in sorted(d.items())).encode('ascii')
print('All 4034 groups / 12102 residue counts agree verbatim. Canonical CSV rows first,last,ones,changes,a,b,c (no header, LF):',sha256(encoded).hexdigest())
