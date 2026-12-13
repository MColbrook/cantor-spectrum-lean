#!/usr/bin/env python3
"""Supplementary source/config checks; not a replacement for kernel checking."""
import hashlib
import json
import pathlib
import re

if not __debug__:
    raise SystemExit("Run this audit with Python assertions enabled.")

root = pathlib.Path(__file__).resolve().parent.parent
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
config = json.loads((root / 'comparator.json').read_text(encoding='utf-8-sig'))
assert config['challenge_module'] == 'Challenge'
assert config['solution_module'] == 'Solution'
assert set(config['permitted_axioms']) == allowed
assert set(config) == {'challenge_module', 'solution_module', 'theorem_names', 'definition_names', 'permitted_axioms'}
compared_count = len(config['theorem_names'])
assert compared_count == 30
definition_count = len(config.get('definition_names', []))
assert config['definition_names'] == ['CantorPaper.closedTensorSum', 'CantorPaper.schrodinger']
assert len(set(config['theorem_names'])) == compared_count
assert (root / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
manifest = json.loads((root / 'lake-manifest.json').read_text(encoding='utf-8-sig'))
assert manifest.get('packagesDir') == '.lake/packages', 'Palomar requires .lake/packages for this root project'
assert len(manifest['packages']) == 10
for package in manifest['packages']:
    assert package['type'] == 'git'
    assert re.fullmatch(r'[0-9a-f]{40}', package['rev'])
    assert re.fullmatch(r'https://github.com/[^/?#]+/[^/?#]+(?:\.git)?', package['url'])
mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
assert mathlib['rev'] == '9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52'
tau = next(p for p in manifest['packages'] if p['name'] == 'TauCeti')
assert tau['rev'] == '2d98ec7a2fe297d5f4efbc5a0425d49d53383ce0'

def without_comments_and_strings(text):
    # Lean supports nested block comments. Strings are skipped before scanning
    # declarations, so explanatory prose cannot affect this supplementary audit.
    output, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == '\\':
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            output.append(' ')
        else:
            output.append(text[i])
            i += 1
    assert depth == 0, 'unclosed block comment'
    return ''.join(output)

digests = {}
active_sources = [root / name for name in ['Cantor.lean', 'Challenge.lean', 'Solution.lean']]
active_sources += list((root / 'Cantor').rglob('*.lean'))
for path in sorted(active_sources):
    assert not path.is_symlink()
    raw = path.read_text(encoding='utf-8-sig')
    code = without_comments_and_strings(raw)
    assert re.match(r'\s*module\b', code), path
    assert len(raw.splitlines()) <= 10000, path
    assert not re.search(r'\b(?:axiom|native_decide|ofReduceBool)\b', code), path
    holes = len(re.findall(r'\b(?:sorry|admit)\b', code))
    if path == root / 'Challenge.lean':
        assert holes == compared_count + definition_count
        assert len(raw.splitlines()) <= 1000 and path.stat().st_size <= 100 * 1024
        assert not re.search(r'import\s+(?:Cantor|Solution)\b', code)
    else:
        assert holes == 0, path
        assert not re.search(r'import\s+Challenge\b', code), path
    digests[path.relative_to(root).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()

source_count = len(digests)
for name in ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'comparator.json']:
    digests[name] = hashlib.sha256((root / name).read_bytes()).hexdigest()

expected = {}
for line in (root / 'verification/proof-inputs.sha256').read_text(encoding='ascii').splitlines():
    digest, name = line.split('  ', 1)
    assert name not in expected, name
    expected[name] = digest
assert set(digests) == set(expected), sorted(set(digests) ^ set(expected))
for name, digest in digests.items():
    assert expected[name] == digest, name

print(f'Proof source and input hashes match for {source_count} Lean files and 4 configuration files.')
print(f'Source checks passed. {compared_count} theorem and {definition_count} definition holes in Challenge only.')
