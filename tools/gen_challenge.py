#!/usr/bin/env python3
"""Write the comparator challenge: `Comparator/Challenge.lean` and the challenge project.

    python3 tools/gen_challenge.py DIR            write both, with the challenge project in DIR
    python3 tools/gen_challenge.py --check DIR    exit 1 unless both are up to date

The challenge is the one file `Comparator/Challenge.lean`, which imports only Mathlib. It states
Theorems 2.1 and 2.2 with `sorry`, after every definition they use. The definitions are the bodies
of six files, in this order: `WordRAM/Model.lean` and `WordRAM/Space.lean` of the pinned WordRAM
package and `MinorDecomp/Statement/{Graph,Surface,Society,Main}.lean`. The body of a file is the
file without its `module` line, its imports, its module comments `/-! ... -/` and the definitions
of `UNUSED`, which the statements do not use, so that the challenge stays within the 1000 lines
that a submission allows. Each body opens a section with `@[expose] public section`, and the
challenge closes it with `end` after the body, so that no `open` or option of one body reaches the
next. The imports of the challenge are the Mathlib imports of the six files. This script checks
that the six files import only Mathlib and each other.

The challenge project in DIR holds the challenge and the files of a Lake project that needs only
Mathlib. Its lakefile requires Mathlib at the revision of `./lake-manifest.json`, and its manifest
is that manifest restricted to Mathlib and its dependencies. The WordRAM files and Mathlib's
manifest are read under `.lake/packages`, so run this after Lake has fetched the dependencies.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
IMPORT = re.compile(r'^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)',
                    re.M)
WORDRAM = ['Model', 'Space']
# The definitions of the WordRAM files that the statements do not use, which the challenge leaves
# out: the distribution of random bits, and the word size for runs in linear space.
UNUSED = {'WordRAM/Model.lean': ['coins'], 'WordRAM/Space.lean': ['linearWordSize']}
STATEMENT = ['Graph', 'Surface', 'Society', 'Main']
SECTION = '@[expose] public section\n'
# A submission allows a challenge of at most this many lines.
MAX_LINES = 1000

HEADER = '''/-!
# Graph minor decomposition in almost-linear time: the statements to be proved

This file states Theorems 2.1 and 2.2 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time*, with every definition they use. `tools/gen_challenge.py`
writes it from `WordRAM/Model.lean` and `WordRAM/Space.lean` of the WordRAM package, then
`MinorDecomp/Statement/{Graph,Surface,Society,Main}.lean`. Each part below is one of these files
without its imports, its module comments (which explain the definitions) and the definitions that
the statements do not use (`coins` and `linearWordSize`). `Comparator/Solution.lean` proves the
theorems about the library's definitions, and comparator checks that they are the ones here.
-/
'''

THEOREMS = '''public section

namespace MinorDecomp

/-- **Theorem 2.1** (Almost-linear graph minor decomposition). -/
theorem theorem_2_1 : DecompositionStatement := sorry

/-- **Theorem 2.2** (Almost-linear algorithm for societies). -/
theorem theorem_2_2 : SocietyStatement := sorry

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
    """The six files, in dependency order: (path for messages, path on disk)."""
    out = [(f'WordRAM/{s}.lean', package('wordram', f'WordRAM/{s}.lean')) for s in WORDRAM]
    out += [(f'MinorDecomp/Statement/{s}.lean', ROOT / f'MinorDecomp/Statement/{s}.lean')
            for s in STATEMENT]
    return out


def split(rel, text):
    """Split a file into its Mathlib imports and its body. The head of the file is its `module`
    line, its imports and blank lines, and the body is the rest. Each import must be of Mathlib or
    of one of the six files, and the body must contain no import and exactly one `SECTION` line."""
    lines = text.splitlines(keepends=True)
    i = 0
    while i < len(lines) and (lines[i].strip() in ('', 'module') or IMPORT.match(lines[i])):
        i += 1
    head, body = ''.join(lines[:i]), ''.join(lines[i:])
    if not head.startswith('module\n'):
        sys.exit(f'gen_challenge: {rel} does not start with `module`')
    ours = [f'WordRAM.{s}' for s in WORDRAM] + [f'MinorDecomp.Statement.{s}' for s in STATEMENT]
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


def strip_module_docs(rel, body):
    """The body without its module comments `/-! ... -/`, and with each run of blank lines that
    this leaves made one blank line. Other comments, docstrings and strings are kept as they are;
    block comments nest, as in Lean."""
    out, i, n = [], 0, len(body)
    def block_end(j):
        depth = 0
        while j < n:
            if body.startswith('/-', j):
                depth, j = depth + 1, j + 2
            elif body.startswith('-/', j):
                depth, j = depth - 1, j + 2
                if depth == 0:
                    return j
            else:
                j += 1
        sys.exit(f'gen_challenge: {rel} has an unclosed block comment')
    while i < n:
        if body.startswith('/-!', i):
            i = block_end(i)
        elif body.startswith('/-', i):
            j = block_end(i)
            out.append(body[i:j])
            i = j
        elif body.startswith('--', i):
            j = body.find('\n', i)
            j = n if j < 0 else j
            out.append(body[i:j])
            i = j
        elif body[i] == '"':
            j = i + 1
            while j < n and body[j] != '"':
                j += 2 if body[j] == '\\' else 1
            out.append(body[i:j + 1])
            i = j + 1
        else:
            out.append(body[i])
            i += 1
    text = re.sub(r'\n[ \t]*(?=\n)', '\n', ''.join(out))
    return re.sub(r'\n{3,}', '\n\n', text).lstrip('\n')


def drop_unused(rel, body):
    """The body without the definitions `UNUSED[rel]`. A definition is the paragraph (the lines
    between two blank lines) whose first line after its docstring declares it."""
    paras = body.split('\n\n')
    for name in UNUSED.get(rel, []):
        decl = re.compile(r'^(?:noncomputable )?def ' + re.escape(name) + r'\b', re.M)
        hits = [i for i, p in enumerate(paras) if decl.search(p)]
        if len(hits) != 1 or not decl.search(paras[hits[0]].split('-/')[-1]):
            sys.exit(f'gen_challenge: {rel} has no paragraph that is the definition {name}')
        del paras[hits[0]]
    return '\n\n'.join(paras)


def challenge():
    """The text of `Comparator/Challenge.lean`."""
    imports, parts = set(), []
    for rel, path in sources():
        mathlib, body = split(rel, path.read_text())
        body = drop_unused(rel, strip_module_docs(rel, body))
        imports |= set(mathlib)
        parts.append(f'-- The body of `{rel}`.\n{body}end\n')
    head = 'module\n\n' + ''.join(f'public import {m}\n' for m in sorted(imports))
    text = '\n'.join([head, HEADER, *parts, THEOREMS])
    if text.count('\n') > MAX_LINES:
        sys.exit(f'gen_challenge: the challenge has {text.count(chr(10))} lines, more than the '
                 f'{MAX_LINES} that a submission allows')
    return text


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
