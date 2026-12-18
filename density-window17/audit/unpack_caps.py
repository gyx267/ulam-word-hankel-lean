from pathlib import Path
import re
levels={int(k):int(h,16) for k,h in re.findall(r'\|\s*(\d+)\s*=>\s*0x([\da-fA-F]+)',Path('src/LevelsData.lean').read_text())}
assert set(levels)==set(range(18))
# LSB = lane 0. Avoid a big-int shift inside the per-lane loop.
cols=[levels[k].to_bytes(8192,'little') for k in range(1,18)]
caps=bytes(sum((v[i>>3]>>(i&7))&1 for v in cols) for i in range(65536))
Path('caps.bin').write_bytes(caps)
