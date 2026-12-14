"""Rewrite whole-certificate kernel checks `theorem X : C.check = true := by decide +kernel` as one small kernel check per
part (base checks, reach per direction, separation per row) assembled by `Cert.check_of_parts` (HexaBasic.lean), so each kernel
evaluation stays small and the peak memory drops (Palomar profile: 28 GiB). The theorem name and statement are unchanged.
Idempotent (tag below). Usage: python3 scripts/split_certs.py FILE..."""
import re, sys
TAG = '-- split check (scripts/split_certs.py)'
for path in sys.argv[1:]:
    s = open(path).read()
    if 'public import GoldbergRevisited.HexaBasic' not in s and 'check_of_parts' not in open('GoldbergRevisited/HexaBasic.lean').read():
        sys.exit(f'{path}: needs HexaBasic')
    n = 0
    for m_ in list(re.finditer(r'^theorem (\w+) : (\w+)\.check = true := by decide \+kernel$', s, re.M)):
        name, cert = m_.group(1), m_.group(2)
        d = re.search(rf'^def {cert} : Cert where\n((?:  .*\n)+)', s, re.M)
        if not d: print(f'{path}: {cert} not a plain Cert where-block, left whole'); continue
        mm = re.search(r'^  m := (\d+)$', d.group(1), re.M); rows = int(mm.group(1))
        p = f'{cert}_'
        out = [TAG,
               f'theorem {p}base : ({cert}.orthoOK && {cert}.normalsOK && {cert}.detOK && {cert}.tetsIdxOK && {cert}.tetSepOK && {cert}.volOK) = true := by decide +kernel']
        for r in range(3):
            out.append(f'theorem {p}reach{r} : ({cert}.allCorners.all fun u => {cert}.allCorners.all fun w => decide (dotQ ({cert}.dual {r}) u - dotQ ({cert}.dual {r}) w < (({cert}.reach : ℚ) + 1) * {cert}.delta)) = true := by decide +kernel')
        for i in range(rows):
            out.append(f'theorem {p}row{i} : {cert}.sepRow ⟨{i}, by decide⟩ = true := by decide +kernel')
        out.append(f'theorem {name} : {cert}.check = true :=\n  Cert.check_of_parts {p}base\n    (Cert.reachOK_of fun r => by fin_cases r; exacts [{p}reach0, {p}reach1, {p}reach2])\n    (fun i => by fin_cases i; exacts [{", ".join(f"{p}row{i}" for i in range(rows))}])')
        s = s.replace(m_.group(0), '\n'.join(out), 1); n += 1
    open(path, 'w').write(s); print(path, 'split', n)
