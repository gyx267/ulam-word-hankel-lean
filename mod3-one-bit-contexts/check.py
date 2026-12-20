"""Check the finite inputs to the one-bit context proof. Standard library only."""

from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run without -O so that assertions are active.")


@lru_cache(None)
def ulam(w):
    assert w
    return len(w) == 1 or len(cuts(w)) == 1


def cuts(w):
    """Return right-child lengths. Leading zeros and unequal children matter."""
    return tuple(j for j in range(1, len(w))
                 if w[:-j] != w[-j:] and ulam(w[:-j]) and ulam(w[-j:]))


def h(w):
    return 1 if (int(w, 2) + len(w) % 2) % 3 == 0 else Fraction(-1, 2)


def check_identities():
    for n in range(3, 13):
        m = n - 1
        words = [''.join(z) for z in product('01', repeat=m)]
        long = [v for v in words if ulam(v)]
        b = sum(map(h, long)) / len(long)
        right = set()
        pairs = []
        degree_term = choice_term = 0
        for v in long:
            assert h(v+'0') + h(v+'1') == -h(v)
            mask = []
            for a in '01':
                w = v + a
                ok = not any(ulam(v[:n-j]) and ulam(v[n-j:]+a)
                             and v[:n-j] != v[n-j:]+a for j in range(2, n))
                assert ok == ulam(w)
                pairs.append((int(ok), h(w)))
                if ok:
                    right.add(w)
                    mask.append(a)
            degree_term -= (len(mask) * (h(v) - b))
            if h(v) != 1 and len(mask) == 1:
                choice_term += 1 if h(v+mask[0]) == 1 else -1
        left = {w[::-1] for w in right}
        direct = {v+a for v in words for a in '01'
                  if cuts(v+a) in ((1,), (m,))}
        assert not left & right and direct == left | right
        alpha = Fraction(len(right), len(pairs))
        lhs = sum(h(w) + b/2 for w in direct)
        assert lhs == 2 * sum((ok-alpha)*value for ok, value in pairs)
        assert lhs == degree_term + Fraction(3, 2) * choice_term
    print("Literal split, reversal and centering checks passed for n=3..12")


def state(w, k):
    assert len(w) >= 2*k-2
    # The induction in the note then rules out all longer internal factors.
    assert not any(ulam(w[i:i+j]) for j in range(k, 2*k-1)
                   for i in range(1, len(w)-j+1))
    return w[-(2*k-3):], tuple(ulam(w[:i]) for i in range(len(w)-k+2, len(w)+1))


def step(s, a):
    tail, flags = s
    k = len(flags)+1
    x = tail + a
    assert len(x) == 2*k-2
    assert not any(ulam(x[-j:]) for j in range(k, 2*k-1))
    lengths = tuple(j for j in range(1, k) if flags[-j] and ulam(x[-j:]))
    return (x[1:], flags[1:]+(len(lengths) == 1,)), lengths


def walk(s, text):
    for a in text:
        s, _ = step(s, a)
    return s


BASE = '110110010110100110010110100110010'
A = '110100110010'
C = '011111110010'
ENTRIES = ('010110010111100110010110100110010',
           '110110010111100110010110100110010', BASE)
END = {
    '1': ((1, 2, 13, 22), (1, 10)),
    '1101': ((1,), (1, 4, 8, 12, 17)),
    '': ((1, 4, 12, 21), (1,)),
    '0111111001': ((1,), (1,)),
}


def graph():
    # Read only the row data. Reconstruct every reachable state from BASE.
    path = Path(__file__).resolve().parents[1] / 'growth' / 'UlamWeightedSCCFast.lean'
    rows = re.findall(r'⟨(\d+), (\d+), (\d+), \[([^\]]*)\]⟩',
                      path.read_text(encoding='utf-8'))
    assert len(rows) == 638
    weights = [int(row[1]) for row in rows]
    edges = []
    for _, _, _, field in rows:
        row = re.findall(r'\((true|false), (\d+)\)', field)
        assert ', '.join('('+b+', '+j+')' for b, j in row) == field
        labels = {str(int(b == 'true')): int(j) for b, j in row}
        assert 0 < len(labels) == len(row) and all(j < 638 for j in labels.values())
        edges.append(labels)
    assert weights[0] == 49872505 and 0 < min(weights) <= max(weights) <= 10**8
    states = {0: state(BASE, 13)}
    todo = deque([0])
    while todo:
        i = todo.popleft()
        assert 10000 * sum(weights[j] for j in edges[i].values()) >= 11425 * weights[i]
        for b, j in edges[i].items():
            s, _ = step(states[i], b)
            if j not in states:
                states[j] = s
                todo.append(j)
            assert states[j] == s
    assert len(states) == 638 and sum(map(len, edges)) == 738
    assert set(edges[0]) == {'1'}
    i = 0
    for b in A:
        i = edges[i][b]
    assert i == 0
    print("638 states, 738 edges, root loop and 11425/10000 weight bound verified")
    return edges


def counts(edges):
    def advance(x, length, forward=False):
        for _ in range(length):
            y = [0]*len(x)
            for i, row in enumerate(edges):
                for j in row.values():
                    if forward:
                        y[j] += x[i]
                    else:
                        y[i] += x[j]
            x = y
        return x

    unit = [1]+[0]*637
    s = advance(unit, 106)
    t = advance(unit, 107, True)
    assert min(s) == min(t) == 3
    for tail in END:
        assert min(advance(s, 10-len(tail))) > 0
    length = 106+12*len(A)+107
    top = max(advance([1]*638, length))
    assert length == 357 and 2*top <= min(s)*min(t)*10**21
    print("Return and exit minima", min(s), min(t), "max row sum at 357", top)


def interfaces():
    assert len(A) == len(C) == 12 and C[0] == '0' and A[0] == '1'
    entries = [v+A*4 for v in ENTRIES]
    assert all(len(v) == 81 and int(v, 2)%3 == r for r, v in enumerate(entries))
    assert [i+1 for i, bits in enumerate(zip(*entries)) if len(set(bits))>1] == [1, 12]
    s = state(entries[2], 31)
    assert all(state(v, 31) == s for v in entries)
    root = state(BASE+A*5, 31)
    assert walk(s, A) == root
    assert walk(root, A) == walk(root, C+A*5) == root
    assert state(BASE+A*5+C+A*5, 31) == root
    print("Three 81-bit entries and the 31-safe replacement verified")
    masks = set()
    for tail, expected in END.items():
        u = walk(root, tail)
        assert u[1][-1]
        got = tuple(step(u, b)[1] for b in '01')
        assert got == expected
        mask = ''.join(b for b, js in zip('01', got) if js == (1,))
        masks.add(mask)
        print("tail", repr(tail), "mask", repr(mask), "cuts", got)
        # Direct recursion on examples, including both new block variants.
        for v in entries:
            for middle in (A*12, A*5+C+A*6, A*6+C+A*5):
                w = v + middle + tail
                assert ulam(w) and tuple(cuts(w+b) for b in '01') == got
    assert masks == {'', '0', '1', '01'}


if __name__ == '__main__':
    check_identities()
    counts(graph())
    interfaces()
    print("All finite inputs passed. No test of the asymptotic conjecture.")
