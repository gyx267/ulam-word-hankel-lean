# One-bit Ulam extensions with identical cuts across three residues

**Status.** AI-generated proof and verification code by OpenAI Codex. This note proves a finite-state construction for all sufficiently large lengths and a relative growth bound. It has no Lean formalization. The full-language [condition (F)](../mod3-short-side) even for shorter side 1, and equidistribution modulo 3, remain open.

**Result.** For every long length $m\ge257$ and **each** of the four possible sets of successful last bits there are at least

$$
0.49872505\,(1.1425)^{m-257}
$$

disjoint triples of length-$m$ Ulam contexts. Each triple has one context of each residue modulo 3. The three words agree everywhere except possibly positions **1 and 12**, indexed from the left. For each appended bit they have identical lists of legal cuts, including on failure. The triples cancel exactly in a recentered formula for the shorter-side-1 error. A separate comparison shows that the family obtained from ordinary walks of the 638-state graph has **exponentially vanishing relative weight**. We give two successively larger constructions to quantify this limitation.

## 1. Which bits succeed?

The two letters are Ulam. A longer word is Ulam precisely when exactly one cut has distinct Ulam children. Write $U_m$ for the length-$m$ set and $T_m=|U_m|$. Keep leading zeros. Set $n=m+1$ with $m\ge2$. For $v\in U_m$ write $A(v)=\{a\in\{0,1\}:va\in U_n\}$. The cut $v\mid a$ is legal. Thus $a\in A(v)$ exactly when **no** $2\le j\le m$ satisfies all three tests

$$
p=\operatorname{pref}_{n-j}(v)\in U_{n-j},\qquad
z=\operatorname{suff}_{j-1}(v)a\in U_j,\qquad
p\ne z.
$$

Only the middle cut at $2j=n$ needs the equality exclusion. Reversal preserves Ulam membership by induction on cuts. It multiplies the binary residue by $(-1)^{n-1}$ since $2\equiv-1\bmod 3$. It therefore preserves the score $h(w)$, equal to 1 if $[w]+(|w|\bmod 2)\equiv0\bmod 3$ and $-1/2$ otherwise. The two orientations of a successful one-bit cut are disjoint and exchanged by reversal. We can work only on the right and double the result.

Let $b_m$ be the mean score over $U_m$, $d(v)=|A(v)|$, and $\alpha=\sum_v d(v)/(2T_m)$. Direct reduction of $2[v]+a$ gives $h(v0)+h(v1)=-h(v)$. A central $v$ (score 1) gives two noncentral outputs. Any other $v$ gives exactly one central output. Since $b_1=-1/2$, the definition from [the shorter-side note](../mod3-short-side) gives

$$
\begin{aligned}
T_n E_{n,1}
 &=2\sum_{v\in U_m}\sum_{a\in A(v)}(h(va)+b_m/2)\\
 &=2\sum_{v\in U_m}\sum_{a=0}^1
   (\mathbf1_{a\in A(v)}-\alpha)h(va). \tag{1}
\end{aligned}
$$

Indeed the constant correction on either line is $2\alpha T_m b_m$. In the **second** line, every triple with the same $A(v)$ and three distinct residues contributes zero. For each fixed bit the affine map on residues is a permutation. The first line has a different allocation of the correction to individual contexts. In that line the triple contributes $3d(v)b_m$ after doubling, even though its raw score sum is zero.

For an alternative full-language target, set $t(v)=0$ unless $v$ is noncentral with $d(v)=1$. In that case put $t(v)=1$ when the successful bit gives the central output and $-1$ otherwise. Then $\sum_{a\in A(v)}h(va)=-d(v)h(v)/2+3t(v)/4$ by the three possible degrees. Hence

$$
T_n E_{n,1}=-\sum_{v\in U_m}d(v)(h(v)-b_m)
                 +\frac32\sum_{v\in U_m}t(v). \tag{2}
$$

This separates correlation with the number of successful bits from preference between the two bits. Only the **combined** right side needs to be $o(T_n)$ for this case of (F).

## 2. Finite memory and synchronized entries

Call a word $k$-safe when it has no Ulam factor of length $k$ through $2k-2$ starting strictly after the first position. No longer Ulam factor can start there either. Otherwise a shortest such factor of length at least $2k-1$ has a Ulam child of length at least $k$ at a strictly smaller length, a contradiction.

For a $k$-safe word of length at least $2k-2$ retain the last $2k-3$ bits and the Ulam flags of the last $k-1$ nonempty prefixes, in increasing order of length. On appending a bit, test the new suffixes of lengths $k$ through $2k-2$ for safety. If all pass, every legal cut has right length $1\le j<k$. Its left child has length at least $k$ and its flag is the $j$-th from the end of the old list. Thus there is no equality exception here. The right child is known from the bit window. Counting the legal cuts updates the flag list and yields the entire cut list. Equal states transfer every safe continuation and its new cut lists, one bit at a time.

Use the following strings. Powers denote repeated concatenation.

    B0 = 010110010111100110010110100110010
    B1 = 110110010111100110010110100110010
    B2 = 110110010110100110010110100110010
    P  = 110100110010
    C  = 011111110010

The three entries $B_r P^4$ have length 81, residue $r$, and identical 31-safe states. Their differences are confined to the two specified positions. Appending the same continuation preserves the three distinct residues. These and the following finite assertions are checked by [check.py](check.py) from the literal distinct-cut recursion.

Let $G$ be the edge-count matrix from the ordered rows in [the existing growth data](../growth/UlamWeightedSCCFast.lean), with edges directed from row to successor. From $B_2$ the checker reconstructs the 13-safe states along every edge, verifies consistency on every visit, and reaches all 638 vertices. Outgoing labels are distinct at each vertex. The only label at root 0 is 1, and $P$ is a root loop. All ordinary walks from the root are therefore 13-safe continuations of $B_2$ and also preserve 31-safety once the length threshold has been reached.

For any ordinary history starting with $B_2 P^4$ and ending at vertex 0, appending $P^5$ gives the same 31-state $R$ as $B_2 P^5$. Indeed the 60 appended bits cover the final 59 bits and the final 30 prefix flags are determined by the shared 13-state at 0. The checker verifies that both $P$ and $CP^5$ are 31-safe loops at $R$. Consequently all three strings

$$
P^{12},\qquad P^5 C P^6,\qquad P^6 C P^5
$$

of length 144 end in the same 31-state when started at such a root. The last two strings cannot be ordinary graph walks from 0 since $C$ starts with 0.

For clarity, keep a reference history starting with $B_2 P^4$ and following only ordinary graph walks. In the actual history one can choose any entrance and replace the displayed ordinary loop by either alternative at the designated root visits. The two histories have equal 31-states initially, after each ordinary segment by safety transfer, and after each replacement by the loop check. This induction permits arbitrarily many replacements. It requires no claim of 13-safety for a modified history.

## 3. Counting a hierarchy of continuations

A block starts at vertex $i$ and ends at $j$. Allow all ordinary 357-step walks. In addition allow an ordinary 106-step walk from $i$ to 0, one of the first $\ell$ alternative loops in the display, and an ordinary 107-step walk from 0 to $j$, for $\ell=0,1,2$. Keep the ordinary loop in the reference history. Write

$$
M_{ij}=(G^{106})_{i0}(G^{107})_{0j},\qquad
H_\ell=G^{357}+\ell M.
$$

These are exact counts of distinct labels, with unambiguous endpoints given the starting vertex. The first 106 bits determine their path. The two alternatives break the ordinary root label at different fixed positions, and the last 107 bits again determine a unique path from 0. Ordinary labels never break the graph rule. Blocks have fixed boundaries, so their counts multiply.

For $u=m-257=357q+r$ with $0\le r<357$, start at 0, take $q$ blocks followed by $r$ ordinary edges, and write the number of choices as

$$
N_\ell(u)=e_0^\top H_\ell^q G^r \mathbf1.
$$

For each terminal string $z$ below, take one fixed ordinary return from the current vertex to 0 of length $116-|z|$, then append $P^5 z$. Such returns exist from every vertex by the finite count check. This adds 176 bits, giving $81+u+176=m$. At the start of $z$ the 31-state is $R$. The checker verifies that the context ends Ulam, that both one-bit continuations stay 31-safe, and that their legal right lengths are exactly as follows.

| $z$ | after 0 | after 1 | $A(v)$ |
|---|---|---|---|
| 1 | 1, 2, 13, 22 | 1, 10 | empty |
| 1101 | 1 | 1, 4, 8, 12, 17 | 0 only |
| empty | 1, 4, 12, 21 | 1 | 1 only |
| 0111111001 | 1 | 1 | both |

For each fixed mask and each block choice, varying the entry gives a triple. Different walks remain distinct in the fixed $u$-bit segment. Different entries or masks cannot collide. Thus each family has $12N_\ell(u)$ contexts and $12N_\ell(u)$ right successes. With reversal it gives $24N_\ell(u)$ distinct one-bit successes at length $n=m+1$.

The input weights satisfy $0<w_i\le10^8$, $w_0=49872505$ and $10000Gw\ge11425w$ entrywise. Iteration yields

$$
N_0(u)=e_0^\top G^u\mathbf1
   \ge 0.49872505\,(1.1425)^u.
$$

This proves the claimed lower bound for each mask. All returns can be fixed by the first available label in lexicographic order that still permits completion. The finite graph, fixed blocks, bounded remainders and finite endings give a finite-state construction.

## 4. Why this cancellation alone is insufficient

The two factors of $M_{ij}$ each have minimum 3. Also $M\le G^{357}$ by using the ordinary loop in the same slot. The maximum row sum of $G^{357}$ is 1120074177887043916294. Hence $H_1\le 2G^{357}\le10^{21} M$ entrywise. With $\eta=1+10^{-21}$ we have $H_{\ell+1}\ge\eta H_\ell$ for $\ell=0,1$. Nonnegativity and induction give $N_{\ell+1}(u)\ge\eta^q N_\ell(u)$.

In particular, for $\ell=0,1$ the fraction of **all** length-$n$ Ulam words contributed by the successful outputs of family $\ell$, in both orientations, satisfies

$$
\frac{24N_\ell(u)}{T_n}
 \le \frac{N_\ell(u)}{N_2(u)}
 \le \eta^{-(2-\ell)q}.
$$

The same bound holds for its share of the one-bit successes, and for its contexts relative to $T_m$. The exponential comparison is deliberately conservative. It also implies that any construction yielding at most a fixed multiple of the number of ordinary root walks of length $m+O(1)$ has vanishing weight at this scale. A bounded increase of walk length costs at most a bounded power of two, and every shorter walk has an extension.

This is an obstruction to covering a nonvanishing fraction by the ordinary graph family. It does **not** give an upper bound tending to zero for the relative weight of family 2. Nor does it control the signed remainder outside the triples in (1). Even large numbers of exactly cancelling triples leave the full-language estimate (2) unresolved.

## Replay

From the repository root, with Python 3.9 or later and no external packages, run

    python3 mod3-one-bit-contexts/check.py

The script uses the existing Lean file solely as graph data. It checks the finite proof inputs by exact integer arithmetic, tests (1) and (2) on literal words through length 12, and cross-checks the endpoint table by direct recursion on examples with each loop choice. The all-length statements follow from the inductions and counting arguments above.
