# Goldberg Revisited Part III (DICTO, with Claude (Anthropic)): cap how many heavy certificate modules Lake builds at once.
# Palomar builds on 16 cores within 28 GiB; one part module (Hepta7V/XIII/XVIIIpNN) needs about 4.2 GB (measured 14 Dec
# 2026), so 16 at once exceed the cap. The 76 part modules are put in LANES chains: each imports the previous module of
# its lane, so at most LANES of them build together. Imports only: no statement or proof changes (theorem names are
# unique across the part modules). Idempotent. Usage: python3 scripts/chain_parts.py [LANES]
import os, re, sys
LANES = int(sys.argv[1]) if len(sys.argv) > 1 else 4
lib = 'GoldbergRevisited'; TAG = '-- lane import (scripts/chain_parts.py)'
parts = sorted(f[:-5] for f in os.listdir(lib) if re.fullmatch(r'Hepta7(V|XIII|XVIII)p\d+\.lean', f))
for k, m in enumerate(parts):
    p = os.path.join(lib, m + '.lean'); src = open(p).read()
    src = re.sub(r'\npublic import [^\n]+  ' + re.escape(TAG), '', src)          # drop an old lane import
    if k >= LANES:
        prev = parts[k - LANES]; lines = src.split('\n')
        i = max(j for j, l in enumerate(lines) if l.startswith('public import '))
        lines.insert(i + 1, f'public import {lib}.{prev}  {TAG}'); src = '\n'.join(lines)
    open(p, 'w').write(src)
print(len(parts), 'part modules in', LANES, 'lanes; longest lane', -(-len(parts) // LANES))
