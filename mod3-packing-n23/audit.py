"""Check both bounds at n=23, using only the Python standard library and two text files."""
from itertools import combinations
from pathlib import Path
import base64
import sys

HERE = Path(__file__).resolve().parent
N = 1 << 23

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def ulam():
    # Length is part of a word's identity, including leading zeroes.
    words = [[], [0, 1]]
    for n in range(2, 24):
        counts = bytearray(1 << n)
        for j in range(1, n):
            for a in words[n-j]:
                base = a << j
                for b in words[j]:
                    if n != 2*j or a != b:
                        counts[base + b] += 1
        words.append([x for x, h in enumerate(counts) if h == 1])
    return counts, len(words[23]), sum(w % 3 == 2 for w in words[23])

BITS = [1 << i for i in range(23)]

def pairs(c, hits):
    # Either two one-bit neighbours of c, or one neighbour x and a
    # second step from x. Order pairs by their residue-0 then residue-1 word.
    neighbours = [c ^ i for i in BITS if hits[c ^ i] == 1]
    pairs01 = [(x, y) for x in neighbours if x % 3 == 0
              for y in neighbours if y % 3 == 1]
    for x in neighbours:
        residue = x % 3
        for j in BITS:
            y = x ^ j
            if hits[y] == 1 and y % 3 == 1 - residue:
                pairs01.append((x, y) if residue == 0 else (y, x))
    return sorted(pairs01)

def check_matching(hits, rare, out):
    used = bytearray(N)
    groups = 0
    text = (HERE / "matching.b64").read_bytes()
    codes = base64.b64decode(b"".join(text.split()), validate=True)
    require(len(codes) == rare, "wrong number of ranks")
    roots = (x for x in range(2, N, 3) if hits[x] == 1)
    for c, rank in zip(roots, codes):
        if rank == 0:
            continue
        opts = pairs(c, hits)
        require(rank <= len(opts), "invalid rank")
        a, b = opts[rank - 1]
        for residue, x in enumerate((a, b, c)):
            require(0 <= x < N and hits[x] == 1 and x % 3 == residue, "bad triple")
            require(not used[x], "word used twice")
            used[x] = 1
        require(bin((a ^ b) | (b ^ c)).count("1") == 2, "not a two-bit face")
        if out is not None:
            print(a, b, c, file=out)
        groups += 1
    return groups

masks = [(1 << i, 1 << j) for i, j in combinations(range(23), 2)]
def options(c, hits):
    for i, j in masks:
        x, y, z = c ^ i, c ^ j, c ^ i ^ j
        for a, b in ((x, y), (x, z), (y, z)):
            if hits[a] == hits[b] == 1 and {a % 3, b % 3} == {0, 1}:
                yield {a, b}

def main():
    hits, total, rare = ulam()
    require(len(sys.argv) <= 2, "usage: python3 audit.py [new-output.txt]")
    if len(sys.argv) == 2:
        with Path(sys.argv[1]).open("x", newline="\n") as out:
            lower = check_matching(hits, rare, out)
    else:
        lower = check_matching(hits, rare, None)
    data = {"Z": set(), "R": set(), "S": set()}
    with (HERE / "counts.txt").open() as f:
        for row in f:
            tag, value = row.split()
            x = int(value)
            require(0 <= x < N and hits[x] == 1 and x not in data[tag], "bad entry")
            require((x % 3 == 2) == (tag != "S"), "wrong residue")
            data[tag].add(x)
    Z, R, S = (data[tag] for tag in "ZRS")
    require(Z.isdisjoint(R), "overlapping roots")
    for c in Z:
        require(not any(options(c, hits)), "not isolated")
    for c in R:
        pairs = list(options(c, hits))
        require(pairs and all(pair & S for pair in pairs), "unforced root")

    # Four blocks of roots, related by reversal and complementation.
    # Regenerate and check their options without relying on symmetry.
    special = set()
    for block in ((5954105, 1612337, 1219124, 1219121),
                  (5123501, 4598924, 1453220, 4598948),
                  (2434502, 6776270, 7169483, 7169486),
                  (3265106, 3789683, 6935387, 3789659)):
        require(len(set(block)) == 4 and special.isdisjoint(block), "overlapping blocks")
        require(all(hits[x] == 1 and x % 3 == 2 for x in block), "bad block")
        special.update(block)
        P, Q, T, V = [list(options(c, hits)) for c in block]
        require(all((P, Q, T, V)), "ineligible root")
        require(not any(p.isdisjoint(q) and (p | q).isdisjoint(t)
                        and (p | q | t).isdisjoint(v)
                        for p in P for q in Q for t in T for v in V), "block admits all four")
    require(special.isdisjoint(Z | R), "double-counted root")
    upper = rare - len(Z) - (len(R) - len(S)) - 4
    print("U23", total, "residue 2", rare, "Z", len(Z), "R", len(R), "S", len(S))
    print("lower", lower, "upper", upper)
    require(lower == upper, "gap between bounds")
    print(f"PASS optimum {lower} triples, {3*lower}/{total} = {3*lower/total:.8%}")

if __name__ == "__main__":
    main()

