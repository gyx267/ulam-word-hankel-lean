"""Finite, independent checks of the short-side identities. Python 3 standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product


def require(ok, what):
    if not ok:
        raise ValueError(what)


def h(w):
    return F(1) if (int(w, 2) + len(w) % 2) % 3 == 0 else F(-1, 2)


def flip(w):
    return w.translate(str.maketrans("01", "10"))


def check_full(limit):
    U = [None, {"0", "1"}]
    b = [None, F(-1, 2)]
    for n in range(2, limit + 1):
        cuts = {}
        for bits in product("01", repeat=n):
            w = "".join(bits)
            cuts[w] = [i for i in range(1, n) if w[:i] in U[i]
                       and w[i:] in U[n-i] and w[:i] != w[i:]]
        U.append({w for w in cuts if len(cuts[w]) == 1})
        T = len(U[n])
        b.append(sum(map(h, U[n])) / T)
        per_side = Counter()
        success_bias = Counter()
        failure = Counter()
        orbit = defaultdict(list)
        for i in range(1, n):
            j = n - i
            s = min(i, j)
            p = F(2, 3) * (1 - b[i] * b[j])
            for u in U[i]:
                for v in U[j]:
                    w = u + v
                    if cuts[w] == [i]:
                        per_side[s] += 1
                        success_bias[s] += h(w)
                        key = (i, min(u, flip(u)), min(v, flip(v)))
                        orbit[key].append(h(w))
                    else:
                        failure[s] += int(h(w) < 0) - p
        require(sum(per_side.values()) == T, "successful marks")
        W = {s: F(per_side[s], T) for s in range(1, n // 2 + 1)}
        D = {s: F(success_bias[s], T) for s in W}
        E = {s: D[s] - W[s] * b[s] * b[n-s] for s in W}
        for s in W:
            require(E[s] == F(3, 2) * failure[s] / T, "signed failure identity")
        for k in range(n // 2 + 1):
            prediction = sum(W[s] * b[s] * b[n-s] for s in W if s <= k)
            errors = sum(E[s] for s in W if s <= k)
            tail = sum(D[s] for s in W if s > k)
            require(b[n] == prediction + errors + tail, "truncation identity")
        absolute = F(0)
        for (i, _, _), z in orbit.items():
            require(len(z) in (2, 4), "orbit count")
            require(sum(z) / len(z) in (F(-1, 2), F(1, 4), F(1)), "orbit mean")
            absolute += abs(sum(z) - len(z) * b[i] * b[n-i])
        delta = max(abs(b[i] * b[n-i]) for i in range(1, n))
        require(absolute / T >= (1 - b[n])/3 - delta, "orbit obstruction")
    print("PASS full language, all split bins and cutoffs, n=2..%d" % limit)


def check_sparse(limit):
    # Prefixes and suffixes of words with at most two ones stay in this set.
    # Try literal cuts without any no-carry filter or dyadic formula.
    U = [None, {0, 1}]
    for n in range(2, limit + 1):
        words = set()
        histogram = Counter()
        central = Counter()
        for wt in (0, 1, 2):
            for positions in combinations(range(n), wt):
                w = sum(1 << i for i in positions)
                unique = 0
                for j in range(1, n):  # j is the suffix length
                    a = w >> j
                    if a not in U[n-j]:
                        continue
                    v = w & ((1 << j) - 1)
                    if v in U[j] and (2*j != n or a != v):
                        if unique:
                            unique = 0
                            break
                        unique = n - j  # prefix length
                if unique:
                    words.add(w)
                    if wt == 2:
                        histogram[unique] += 1
                        if (w + n % 2) % 3 == 0:
                            central[unique] += 1
        U.append(words)
        if n < 8 or n & (n - 1):
            continue
        M = n // 2
        k = M.bit_length() - 1
        total = sum(histogram.values())
        require(2*total == M*M + (k-1)*M - 2, "layer total")
        require(central == Counter({M: M-1}), "central words")
        tv = F(1, 1 << k)  # missing levels of the limiting distribution
        for j in range(1, n):
            d = j & -j
            expected = 0 if j % 2 else d * (d+2)//4 - int(j == M)
            require(histogram[j] == expected, "position count")
            if j % 2 == 0:
                for length in (j, n-j):
                    cells = Counter(x % 3 for x in U[length] if x > 0 and x & (x-1) == 0)
                    require(cells[0] == 0 and cells[1] == cells[2] > 0, "one-one symmetry")
                if j != M:
                    require(histogram[j] > 0 and not central[j], "conditional obstruction")
                tv += abs(F(histogram[j], total) - F(2*d*d, n*n))
        require(tv/2 <= F(2*k, n), "total variation bound")
        partial = 0
        for K in range(1, M):
            partial += histogram[K] + histogram[n-K]
            require(F(partial, total) <= F(16*K*K, n*n), "short-side window")
        print("PASS n=%d two-one total=%d midpoint=%d central=%d TV=%s"
              % (n, total, histogram[M], central[M], tv/2))


if __name__ == "__main__":
    check_full(13)
    check_sparse(128)
