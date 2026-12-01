#!/usr/bin/env python3
"""Write the comparator challenge: `Comparator/Challenge.lean` and the challenge project.

    python3 tools/gen_challenge.py DIR            write both, with the challenge project in DIR
    python3 tools/gen_challenge.py --check DIR    exit 1 unless both are up to date

The challenge is the one file `Comparator/Challenge.lean`, which imports only Mathlib. It states
Theorems 2.1 and 2.2 with `sorry`, after every definition they use. The definitions are the bodies
of five files, in this order: `WordRAM/Model.lean` of the pinned WordRAM package and
`MinorDecomp/Statement/{Graph,Surface,Society,Main}.lean`. The body of a file is the file without
its `module` line and its imports, byte for byte. Each body opens a section with
`@[expose] public section`, and the challenge closes it with `end` after the body, so that no
`open` or option of one body reaches the next. The imports of the challenge are the Mathlib imports
of the five files. This script checks that the five files import only Mathlib and each other.

The challenge project in DIR holds the challenge and the files of a Lake project that needs only
Mathlib. Its lakefile requires Mathlib at the revision of `./lake-manifest.json`, and its manifest
is that manifest restricted to Mathlib and its dependencies. `WordRAM/Model.lean` and Mathlib's
manifest are read under `.lake/packages`, so run this after Lake has fetched the dependencies.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
IMPORT = re.compile(r'^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)',
                    re.M)
STATEMENT = ['Graph', 'Surface', 'Society', 'Main']
SECTION = '@[expose] public section\n'

HEADER = '''/-!
# Graph minor decomposition in almost-linear time: the statements to be proved

This file states Theorems 2.1 and 2.2 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time*, with every definition they use. It imports only Mathlib.

* `MinorDecomp.theorem_2_1`: Theorem 2.1. One deterministic program reads a finite simple graph
  `H` and a finite simple graph `G`, and returns an `H`-minor model, or when there is none a tree
  decomposition of bounded adhesion whose torsos have bounded order or an almost embedding in a
  surface where `H` does not embed, in time `O_H((N+2)^{1+o(1)})` and with output size
  `O_H(N+1)`.
* `MinorDecomp.theorem_2_2`: Theorem 2.2. One deterministic program reads `q ≥ 4` and a society
  `(G, Ω)`, and returns a crooked transaction of order `q` or a cylindrical rendition of depth at
  most `36q - 32`, in time `O_q((N+2)^{1+o(1)})`.

The definitions come from five files of the library, in this order: the machine of
`WordRAM/Model.lean` (of the WordRAM package), then `MinorDecomp/Statement/Graph.lean`,
`Surface.lean`, `Society.lean` and `Main.lean`. Each part below is one of these files without its
`module` line and imports, byte for byte, followed by `end`, which closes the section that the
part opens. `tools/gen_challenge.py` writes this file and checks that the parts are the library's
files. The file `Comparator/Solution.lean` proves the theorems about the library's definitions,
which have the same names, and `tools/check_challenge.lean` checks that the definitions of this
file and of the library are the same.
-/
'''

THEOREMS = '''public section

namespace MinorDecomp

/-- **Theorem 2.1** (Almost-linear graph minor decomposition). -/
theorem theorem_2_1 : DecompositionStatement :=
  sorry

/-- **Theorem 2.2** (Almost-linear algorithm for societies). -/
theorem theorem_2_2 : SocietyStatement :=
  sorry

end MinorDecomp
'''

LAKEFILE = '''# The comparator challenge alone: the one file Comparator/Challenge.lean, which imports
# only Mathlib. tools/gen_challenge.py writes this directory.
name = "GraphMinorDecompAlmostLinearChallenge"
defaultTargets = ["Comparator"]

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
relaxedAutoImplicit = false

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "{rev}"

[[lean_lib]]
name = "Comparator"
roots = ["Comparator.Challenge"]
'''


def package(name, rel):
    """The file `rel` of the dependency `name`, under .lake/packages."""
    p = ROOT / '.lake' / 'packages' / name / rel
    if not p.exists():
        sys.exit(f'gen_challenge: {p} not found; fetch the dependencies first '
                 '(for example with `lake exe cache get`)')
    return p


def manifest():
    """This project's manifest, restricted to Mathlib and its dependencies."""
    m = json.loads((ROOT / 'lake-manifest.json').read_text())
    mathlib = json.loads(package('mathlib', 'lake-manifest.json').read_text())
    names = {'mathlib'} | {p['name'] for p in mathlib['packages']}
    pkgs = [p for p in m['packages'] if p['name'] in names]
    if {p['name'] for p in pkgs} != names:
        sys.exit('gen_challenge: lake-manifest.json lacks a dependency of Mathlib')
    m['name'] = 'GraphMinorDecompAlmostLinearChallenge'
    m['packages'] = pkgs
    rev = next(p['rev'] for p in pkgs if p['name'] == 'mathlib')
    return json.dumps(m, indent=1, ensure_ascii=False) + '\n', rev


def sources():
    """The five files, in dependency order: (path for messages, path on disk)."""
    out = [('WordRAM/Model.lean', package('wordram', 'WordRAM/Model.lean'))]
    out += [(f'MinorDecomp/Statement/{s}.lean', ROOT / f'MinorDecomp/Statement/{s}.lean')
            for s in STATEMENT]
    return out


def split(rel, text):
    """Split a file into its Mathlib imports and its body. The head of the file is its `module`
    line, its imports and blank lines, and the body is the rest. Each import must be of Mathlib or
    of one of the five files, and the body must contain no import and exactly one `SECTION` line."""
    lines = text.splitlines(keepends=True)
    i = 0
    while i < len(lines) and (lines[i].strip() in ('', 'module') or IMPORT.match(lines[i])):
        i += 1
    head, body = ''.join(lines[:i]), ''.join(lines[i:])
    if not head.startswith('module\n'):
        sys.exit(f'gen_challenge: {rel} does not start with `module`')
    ours = ['WordRAM.Model'] + [f'MinorDecomp.Statement.{s}' for s in STATEMENT]
    mathlib = []
    for m in IMPORT.findall(head):
        if m == 'Mathlib' or m.startswith('Mathlib.'):
            mathlib.append(m)
        elif m not in ours:
            sys.exit(f'gen_challenge: {rel} imports {m}, which is not Mathlib or a statement file')
    if IMPORT.search(body):
        sys.exit(f'gen_challenge: {rel} has an import after its first declaration or comment')
    if body.count('\n' + SECTION) + body.startswith(SECTION) != 1:
        sys.exit(f'gen_challenge: {rel} does not have exactly one line `{SECTION.strip()}`')
    return mathlib, body


def challenge():
    """The text of `Comparator/Challenge.lean`."""
    imports, parts = set(), []
    for rel, path in sources():
        mathlib, body = split(rel, path.read_text())
        imports |= set(mathlib)
        parts.append(f'-- The body of `{rel}`.\n\n{body}\nend\n')
    head = 'module\n\n' + ''.join(f'public import {m}\n' for m in sorted(imports))
    return '\n'.join([head, HEADER, *parts, THEOREMS])


def project():
    """Map each file of the challenge project to its content (bytes)."""
    text, rev = manifest()
    return {
        '.gitignore': b'/.lake\n',
        'lakefile.toml': LAKEFILE.format(rev=rev).encode(),
        'lake-manifest.json': text.encode(),
        'lean-toolchain': (ROOT / 'lean-toolchain').read_bytes(),
        'Comparator/Challenge.lean': challenge().encode(),
    }


def main():
    args = [a for a in sys.argv[1:] if a != '--check']
    if len(args) != 1:
        sys.exit(__doc__)
    out = Path(args[0])
    want = project()
    root_challenge = ROOT / 'Comparator' / 'Challenge.lean'
    if '--check' in sys.argv:
        have = {p.relative_to(out).as_posix() for p in out.rglob('*')
                if p.is_file() and '.lake' not in p.relative_to(out).parts}
        bad = sorted(have ^ set(want))
        bad += sorted(r for r in set(want) & have if (out / r).read_bytes() != want[r])
        text = want['Comparator/Challenge.lean']
        if not root_challenge.exists() or root_challenge.read_bytes() != text:
            bad.append('Comparator/Challenge.lean (of this repository)')
        if bad:
            sys.exit(f'gen_challenge: not up to date: {", ".join(bad)}; '
                     f'run tools/gen_challenge.py {out}')
    else:
        for p in sorted(out.rglob('*'), reverse=True):
            rel = p.relative_to(out)
            if '.lake' in rel.parts or rel.as_posix() in want:
                continue
            if p.is_dir():
                if not any(p.iterdir()):
                    p.rmdir()
            else:
                p.unlink()
        for rel, data in want.items():
            q = out / rel
            q.parent.mkdir(parents=True, exist_ok=True)
            q.write_bytes(data)
        root_challenge.write_bytes(want['Comparator/Challenge.lean'])
        print(f'wrote {out} and {root_challenge.relative_to(ROOT)}')


if __name__ == '__main__':
    main()
