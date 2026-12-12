#!/usr/bin/env python3
"""Check that DeepMindBridge/Statement.lean copies the Formal Conjectures definitions word for word.

Usage: python3 scripts/check_statement.py PATH_TO_UPSTREAM_HardyLittlewood.lean
(the file FormalConjectures/Wikipedia/HardyLittlewood.lean at the pinned commit).
Compares every `def` block (its docstring and body) by name; prints OK or the differences.
"""
import re, sys

def defs(text):
    out = {}
    lines = text.split('\n')
    for i, l in enumerate(lines):
        m = re.match(r'^(noncomputable )?def (\S+)', l)
        if not m:
            continue
        # docstring above
        s = i
        if i > 0 and lines[i - 1].strip() == '-/':
            s = i - 1
            while not lines[s].startswith('/--'):
                s -= 1
        e = i + 1
        while e < len(lines) and lines[e].strip() and not lines[e].startswith(('/-', '@[', 'theorem', 'def', 'noncomputable', 'end', '--')):
            e += 1
        out[m.group(2)] = '\n'.join(lines[s:e]).rstrip()
    return out

up = defs(open(sys.argv[1]).read())
ours = defs(open('DeepMindBridge/Statement.lean').read())
bad = 0
for name, block in ours.items():
    if up.get(name) != block:
        bad += 1
        print('DIFFERS:', name)
missing = set(up) - set(ours)
need = {'IsPrimeConstellation', 'IsAdmissiblePrimeConstellation', 'Nat.numResidues',
        'Nat.primeTupleCounting', 'FirstHardyLittlewoodConjectureFor'}
for n in need - set(ours):
    bad += 1
    print('MISSING:', n)
print('OK: all copied definitions match' if not bad else f'{bad} problem(s)')
sys.exit(1 if bad else 0)
