#!/usr/bin/env python3
"""Export the challenge from the project `challenge/`, which needs only Mathlib, for comparator.

    python3 tools/export_challenge.py OUT
    lake comparator --challenge-from-export=OUT

Run `lake build` in `challenge/` first. This runs `leanexport` on the module `challenge_module`
of `comparator.json`, with the names that `lake comparator` exports itself: the theorems, the
permitted axioms, the definition holes, the constants built into the kernel, and the quotient
constants when `Quot.sound` is permitted.
"""
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# The constants built into the kernel, as `lake comparator` lists them (Lake/CLI/Check.lean).
PRIMITIVE = ['Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.pow', 'Nat.gcd', 'Nat.div', 'Nat.mod',
             'Nat.beq', 'Nat.ble', 'Nat.land', 'Nat.lor', 'Nat.xor', 'Nat.shiftLeft',
             'Nat.shiftRight', 'String.ofList', 'Char.ofNat', 'List', 'eagerReduce', 'Nat',
             'String', 'String.mk', 'Char', 'optParam', 'autoParam', 'semiOutParam', 'outParam']


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    out = Path(sys.argv[1]).resolve()
    cfg = json.loads((ROOT / 'comparator.json').read_text())
    axioms = cfg['permitted_axioms']
    names = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'] if 'Quot.sound' in axioms else []
    names += cfg['theorem_names'] + axioms + PRIMITIVE + cfg.get('definition_names', [])
    with open(out, 'wb') as f:
        subprocess.run(['lake', 'env', 'leanexport', cfg['challenge_module'], '--', *names],
                       cwd=ROOT / 'challenge', stdout=f, check=True)
    print(f'wrote {out}')


if __name__ == '__main__':
    main()
