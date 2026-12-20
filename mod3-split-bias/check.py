"""Exact finite checks for the split-bias lemma. Python 3, standard library only."""
from array import array
from fractions import Fraction as F
from itertools import product
from collections import Counter


def require(ok, message):
    if not ok:
        raise ValueError(message)


def centre(n):
    return 2 if n % 2 else 0


def census(limit):
    # Generate all legal ordered concatenations. A word has at most n-1 cuts.
    words = [None, array("I", [0, 1])]
    counts = [None]
    for n in range(1, limit + 1):
        if n > 1:
            hits = bytearray(1 << n)
            for i in range(1, n):
                j = n - i
                for a in words[i]:
                    prefix = a << j
                    for b in words[j]:
                        if i != j or a != b:
                            hits[prefix + b] += 1
            words.append(array("I", (w for w, h in enumerate(hits) if h == 1)))
        row = Counter(x % 3 for x in words[n])
        counts.append(tuple(row[r] for r in range(3)))
    return counts


def small_check(counts, limit):
    # Separate string recursion. Enumerate every marked pair, including squares.
    U = [None, {"0", "1"}]
    T = [None] + [sum(row) for row in counts[1:]]
    b = [None] + [F(3 * counts[n][centre(n)] - T[n], 2 * T[n])
                  for n in range(1, len(T))]
    print("n   candidate_pairs   rejected   signed_error/H   dyadic_abs/H")
    for n in range(2, limit + 1):
        cuts = {}
        for bits in product("01", repeat=n):
            w = "".join(bits)
            cuts[w] = [i for i in range(1, n) if w[:i] != w[i:]
                       and w[:i] in U[i] and w[i:] in U[n-i]]
        U.append({w for w in cuts if len(cuts[w]) == 1})
        require(tuple(sum(int(w, 2) % 3 == r for w in U[n])
                      for r in range(3)) == counts[n], "census mismatch")
        A = H = C = V = mass = F(0)
        pos = neg = F(0)
        bins = Counter()
        passed = failed = 0
        for i in range(1, n):
            j = n - i
            p = F(2, 3) * (1 - b[i] * b[j])
            success = other = rejected = rejected_other = 0
            for u in U[i]:
                for v in U[j]:
                    w = u + v
                    y = int(int(w, 2) % 3 != centre(n))
                    other += y
                    if cuts[w] == [i]:
                        success += 1
                    else:
                        rejected += 1
                        rejected_other += y
            pairs = T[i] * T[j]
            require(other == pairs * p, "product identity")
            require(success + rejected == pairs, "lost marks")
            require(F(min(counts[i]), T[i]) <= p <= 1 - F(min(counts[i]), T[i]),
                    "one-sided residue bounds")
            passed += success
            failed += rejected
            A += success * b[i] * b[j]
            H += success * p
            C += rejected_other - rejected * p
            bins[min(i, j).bit_length() - 1] += rejected_other - rejected * p
            pos += rejected_other * (1 - p)
            neg += (rejected - rejected_other) * p
            V += rejected_other * (1 - p) + (rejected - rejected_other) * p
            mass += pairs * p * (1 - p)
        require(passed == T[n] and H > 0, "wrong number of survivors")
        a = A / T[n]
        require(H == F(2, 3) * T[n] * (1 - a), "predicted mass")
        require(C == pos - neg == sum(bins.values()), "signed sum")
        require(b[n] == a + (1 - a) * C / H, "bias recursion")
        require(V == pos + neg and V >= 2 * mass - T[n], "absolute bound")
        require(min(pos, neg) >= mass - T[n], "individual signs")
        print(n, passed + failed, failed, C / H, sum(map(abs, bins.values())) / H)


def main():
    counts = census(23)
    small_check(counts, 13)
    S = F(0)
    lower_units = 0
    print("i   class_0   class_1   class_2   minimum")
    for i, row in enumerate(counts[1:], 1):
        m, t = min(row), sum(row)
        require(row[(centre(i)+1) % 3] == row[(centre(i)+2) % 3], "symmetry")
        print(i, *row, m)
        term = F(m * (t - m), t * (1 << i))
        S += term
        lower_units += (10**6 * term.numerator) // term.denominator
    print("S_23 =", S)
    print("Termwise lower bound in millionths:", lower_units)
    require(lower_units == 675413 and F(27, 40) < F(lower_units, 10**6) <= S,
            "termwise lower bound")
    require(4*S-1 > F(17, 10) and 2*S-1 > F(7, 20), "rational bound")
    print("PASS finite identities through n=13, rational constants through n=23")


if __name__ == "__main__":
    main()
