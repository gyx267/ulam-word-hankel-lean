# A sharp centered mod-3 bias in sparse binary Ulam words

**Scope.** AI-generated research note, not a Lean certificate or a claim of priority. It treats the words with at most two copies of their rarer letter. It **does not** prove or disprove equidistribution of all Ulam words, as asked in [Adutwum et al., Conjecture 1.3](https://arxiv.org/html/2410.01217v2#S1). The main text uses the two-one classification of [Mandelshtam, Theorems 1.5 and 1.9, pp. 3–4](https://arxiv.org/pdf/2211.14229#page=3). Appendix I rederives every needed case from the cut rule. Appendix II gives an arbitrary-length counting algorithm, sharp fluctuation bounds and a cumulative exponent for the weight-two layer.

## 1. Result

Start with 0 and 1. A longer binary word is Ulam precisely when **exactly one cut** gives two nonempty, distinct Ulam words. Leading zeroes count in its length. Let $V(w)$ be its ordinary binary value, and put

$$c_n=(2^n-1)/2\pmod 3,\qquad \omega=\exp(2\pi i/3).$$

Division here is in the field of three elements: $c_n=0$ for even $n$ and $2$ for odd $n$. For a family $A$ of words of length $n$, let $F(A)=\sum_{w\in A}\omega^{V(w)-c_n}$. Let $S_n,T_n$ count length-$n$ Ulam words with exactly one and two ones, respectively, and let $E_n$ count those in the second group with $V(w)=c_n\bmod 3$. Write $s_2(h)$ for the number of set bits of $h$.

For $n\ge5$, let $A_n$ consist of these two groups and their complements. The groups are disjoint and exhaust Ulam words having at most two copies of their rarer letter. Then

$$S_n=2^{s_2(n-1)},\qquad E_n=\begin{cases}
M/2 & n=2M-2,\quad M=2^k,\ k\ge2,\\
M-1 & n=2M,\quad M=2^k,\ k\ge2,\\
0 & \text{otherwise}.
\end{cases}$$

The respective counts in the three classes $V(w)-c_n=0,1,2\bmod 3$ are

$$(2E_n,\ S_n+T_n-E_n,\ S_n+T_n-E_n).$$

In particular,

$$F(A_n)=3E_n-S_n-T_n<0,\qquad
\frac{F(A_n)}{|A_n|}=-\frac12+O(1/n).$$

The normalized counts tend to $(0,1/2,1/2)$. The exponent in the error cannot be improved uniformly: for $M=2^k,\ k\ge2$,

$$T_{2M}=\frac{M^2+(k-1)M}{2}-1,\qquad
T_{2M-2}=\frac{M^2}{4}+\frac{(k-1)M}{2}.$$

Along both exceptional subsequences $E_n/(S_n+T_n)\sim4/n$.

**Small lengths.** The union convention is necessary below length five because the weight classes can overlap. At $n=1,2,3,4$, respectively, the centered counts of the union of all words with at most two copies of one of the letters are $(0,1,1),(0,1,1),(0,2,2),(0,4,4)$. In particular $T_2=0,T_3=2,T_4=0$. The two exceptional sequences above start at 6 and 8, not at 2 or 4.

## 2. Reduction to the central count

Complementation preserves the recursive definition: it bijects valid cuts and preserves distinctness. It sends $V$ to $2^n-1-V$, negating the centered residue. A complement pair therefore contributes $+2$ when centered and $-1$ otherwise.

The word $0^a10^b$ is Ulam exactly when $a$ and $b$ have no common set bit. Indeed no all-zero word of length bigger than one is Ulam, so membership for $(a,b)\ne(0,0)$ is the exclusive-or of the two predecessor memberships, treating a missing predecessor as false. The initial entry is one. The array is Pascal's triangle mod 2; factoring $(1+t)^{a+b}$ over the binary field as the product of $(1+t^{2^i})$ over the set bits of $a+b$ gives the claim. Thus $b$ ranges over the submasks of $n-1$. For even $n$, its parity splits equally, yielding values $1$ and $-1$ rather than $0$. For odd $n$, every $b$ is even, yielding $1$ rather than $2$. No single-one word is centered.

Write a two-one word uniquely as $0^x10^y10^z$, and put $s=x+z$, so $n=s+y+2$. Then

$$V\equiv(-1)^z(1+(-1)^{y+1})\pmod3.$$

If $s$ is odd, even $y$ gives $V=0$ at odd $n$, and odd $y$ gives $V\ne0$ at even $n$. Neither is centered.

For positive $y$, the sole even-$s$ possibilities among Ulam words, by the cited Theorems 1.5 and 1.9, are $y=M-2$ with $M=2^k,\ k\ge2$, and either

* $s=M-2$ with both $x,z$ even; or
* $s=M$ with both $x,z$ positive.

Each is centered because $n$ and $y$ are even. To see why no other case is hidden in the classification: a gap whose binary expansion has two or more zeroes requires odd $s$; an all-ones gap likewise requires odd $s$; and a gap with one internal zero and low bit 1 has only odd permissible diagonals. The gap $y=0$ must be handled separately: at $s=0$ the halves are identical, while for $s>0$ the middle split is always valid, and the only other possibilities remove a single external zero. Induction gives membership exactly at odd $s$. Counting the two displayed families now gives $E_n$. For example $E_6=2$ from $(x,y,z)=(0,2,2),(2,2,0)$, and $E_8=3$ from $(1,2,3),(2,2,2),(3,2,1)$.

For even $n\ge6$, all $n-2$ pairs with $y=1$ and $x+z=n-3$ are Ulam by Theorem 1.9. These noncentral words alone number at least $2E_n$. Hence $T_n\ge3E_n$, also true at odd lengths since $E_n=0$. Adding the single-one group gives the strict sign in §1.

## 3. Exact size on the exceptional lengths

Both lengths here are even. The even-gap Ulam words are precisely the $E_n$ already counted. For an odd gap $y$, $s$ is odd and an end cut would require an even-$s$ Ulam word at that same odd gap, which §2 excludes. Thus only cuts **between** the ones matter.

Let $P$ be the least power of two strictly exceeding $y$, and set

$$X=P-1-(x\bmod P),\qquad Z=P-1-(z\bmod P).$$

Before rejecting an equal split, the possible cuts correspond exactly to pairs

$$t\subseteq_{\rm bit}X,\quad u\subseteq_{\rm bit} Z,\quad t+u=y.$$

This is the one-one criterion applied to $0^x10^t$ and $0^u10^z$. The equal split is $t=z,\ u=x$; it requires $s=y$ and disjoint set bits of $x,z$. A convenient equivalent count is the number of ways to delete set bits from $X,Z$ of total value $D=X+Z-y$. A negative $D$ gives no cut. Equal-value bits in different operands are distinguished.

**Deletion lemma.** If $0\le X,Z<P$ and $X+Z=P+y$ with $P/2\le y<P$, at least three deletions of total $P$ are possible. Both high bits $P/2$ are present. Delete both, or delete either one and lower bits totaling $P/2$. The latter bits exist since the lower parts sum to $y\ge P/2$: pair equal powers of two repeatedly until a group of value $P/2$ is reached. Without such a group all remaining values would be distinct powers below $P/2$, with sum less than $P/2$. These three choices remain at least two even after exclusion of any one cut.

### 3.1. Length $2M$

Here $P\mid 2M$, so $X+Z\equiv y\bmod P$. The deletion lemma excludes the case $X+Z=P+y$. For $X+Z=y$ there is exactly one cut before the equal-split correction. Each of the $y+1$ possible pairs $(X,Z)$ gives $2M/P-1$ nonnegative pairs $(x,z)$: writing $x=iP+(P-1-X)$ and $z=jP+(P-1-Z)$ gives $i+j=2M/P-2$. For $P=2M$ the count is zero. Equality of the half-words is possible only for $y=M-1$, and then all $M$ splits are identical-half cuts since $x+z=M-1$ forces complementary low bits. Subtract these $M$ words and add the $M-1$ even-gap words. For $P\ge4$, the sum of $y+1$ over odd $P/2\le y<P$ is $3P^2/16+P/4$. The block $P=2$ contributes $2(M-1)$. Thus, summing over powers of two,

$$T_{2M}=2(M-1)-1+
\sum_{P=4,8,\ldots,M}(2M/P-1)(3P^2/16+P/4)
=\frac{M^2+(k-1)M}{2}-1.$$

### 3.2. Length $2M-2$

The gap $y=1$ contributes $2M-4$. Otherwise $P\ge4$ and $D\equiv2\bmod P$. For a cut to exist, $D$ must be $2$ or $P+2$. There is no equal split, since it would require $y=M-2$, even.

If $y\equiv3\bmod4$, the two low-bit residues of $X,Z$ sum to 1 or 5. With sum 1 a deletion congruent to 2 is impossible. With sum 5 the residues are 2 and 3, so either of their two bits of value 2 may be deleted, with the same higher-bit choices. There is never exactly one cut. If $y\equiv1\bmod4$ the low residues sum to 3, giving a unique way to delete 2 from the low bits. If $D=P+2$, the remaining pair sums to $P+y$, and the deletion lemma supplies at least three ways to delete the remaining $P$. Therefore exactly one cut occurs precisely at $y\equiv1\bmod4$ and $X+Z=y+2$.

Here $y\le P-3$, so all $y+3$ pairs with this sum are allowed, each giving $2M/P-1$ pairs $(x,z)$ as before. For each $P\ge8$, the sum of $y+3$ over this gap block is $3P^2/32+P/4$. Together with $M/2$ even-gap words, this yields

$$T_{2M-2}=2M-4+M/2+
\sum_{P=8,16,\ldots,M}(2M/P-1)(3P^2/32+P/4)
=\frac{M^2}{4}+\frac{(k-1)M}{2}.$$

The sum is empty for $M=4$. Since $S_n\le n$, the stated asymptotic bias follows.

## 4. A length-pair identity valid away from the exceptional sequences as well

For any $n=2m\ge6$, put $h=m-1$. Then

$$T_n-T_{n-1}=E_n+J_n,\quad
J_n=\begin{cases}
2^{s_2(h)}&h\text{ odd, with exactly one zero in its standard binary expansion},\\
0&\text{otherwise}.
\end{cases}$$

Indeed at length $n-1$ the only possible gaps are even, with odd $s$. Pair $y-1$ there with odd $y$ at length $n$, leaving $x,z$ fixed. For $y=1$ both memberships hold since $s=n-3\ge3$ is odd. For $y=P-1>1$ the odd-$s$ admissible sets coincide by Theorem 1.9. Otherwise no end cuts can contribute on either side: on the even-gap side an even-$s$ neighbor would require $y-1=P-2$.

The counts between the ones, **before** identical halves are excluded, agree. If $x$ is odd and $z$ even, $t$ must be even. Incrementing the even $u$ on the shorter side gives an odd $u$ on the longer side without changing disjointness with $z$; this is a bijection. For even $x$ and odd $z$ increment $t$ instead. Identical halves are impossible at the odd length and possible at the even length only for $s=y=h$ and $x,z$ disjoint.

In that last case let $r$ be the number of zeros in the binary expansion of $y$. Since $x,z$ partition its set bits, at a set bit of $y$ exactly one summand digit of $t,u$ is available, and parity forces its value for either incoming carry. At a zero bit both summand digits are available, yielding two choices for either incoming carry. The final high set bit forces carry-out zero. This gives $2^r$ cuts before deleting the identical one. With $r\ge1$, uniqueness appears exactly at $r=1$. The partition of the set bits of $h$ has $2^{s_2(h)}$ choices. This proves the formula after adding the even-gap words of length $n$.

## 5. Why this does not determine the full distribution

The contribution of $A_n$ is bounded by its size, at most $2n+2\binom n2$. The whole Ulam language grows at least exponentially at all large lengths, by [Kravatskiy's six-state construction, §1 and §4](https://github.com/alexlegeartis/MathNotSlop/blob/main/results/combinatorics/ulam-words-exponential-growth/solution.md). Thus even the persistent signed bias established here becomes negligible after normalization by the size of the whole language. No estimate on the bulk follows from the sign.

More generally, if the eventual lower growth base is $b>1$, every fixed $0<p<1/2$ with $p^{-p}(1-p)^{-(1-p)}<b$ permits deletion of **all** words within Hamming distance $pn$ of either constant word at exponentially small relative cost. Indeed the sum of the binomial coefficients through $pn$ is at most $(p^{-p}(1-p)^{-(1-p)})^n$ by the binomial theorem with weights $p,1-p$. The same argument works for any fixed or polynomial number of reference words. It also bounds words with at most $p(n-1)$ changes between neighboring letters: choose the starting bit and the change positions. For instance $p=0.019$ works already with the cited base $\rho>1.1002$, since the entropy base is below $1.099$. This rules out sparse or low-transition tails alone as sources of a nonvanishing discrepancy.

## 6. Reproduction and independence

Compile and run the accompanying checker in a temporary directory, or from this directory with a local compiler:

    c++ -std=c++17 -O3 -Wall -Wextra -pedantic check_sparse_plus.cpp -o check_sparse
    ./check_sparse

The first pass computes membership of every nonempty binary word through length 19 by inspecting every cut and rejecting equality only for equal lengths and equal bit patterns. An independent sparse pass computes all one-one predecessor entries and all two-one triples through length 512, enumerating every cut between the two ones and testing the two endpoint cuts. It does not use the classification, parity tests, or bit-submask theorem in the membership calculation. It compares with the literal pass wherever both apply and checks the displayed identities afterward. The captured output is in checks-plus.txt. These are finite tests of the derivation, not a substitute for the proofs and not a verification of the full-language conjecture.

## Appendix I. A self-contained proof of the parity input

The classified facts used above also follow directly from the literal cut rule. This alternative argument concerns the same parity phenomenon proved in [Mandelshtam, §§4–5](https://arxiv.org/pdf/2211.14229#page=12); it does not posit a new classification.

Let $f_x(t)$ be the single-one indicator from §2, taking it to be zero for negative arguments. Set

$$C_y(x,z)=\sum_{t+u=y,\ t,u\ge0} f_x(t)f_z(u),\quad
e_y(x,z)=[x+z=y,\ x\mathbin{\&}z=0],\quad D_y=C_y-e_y.$$

Here $\&$ means bitwise AND. The uncorrected count $C$ includes an identical cut when $e=1$; $D$ counts only admissible inner cuts. Write $U(x,z)$ for the double-one indicator at fixed $y$, zero on a negative index. Its complete recurrence is

$$U(x,z)=[D_y(x,z)+U(x-1,z)+U(x,z-1)=1].$$

For the remainder assume $y>0$; §2 treated zero. Whenever $e=1$, the carry argument in §4 gives $C=2^r$, with $r$ the number of zeros in the standard binary expansion of $y$. That calculation is purely digit-based and valid for even $y$ as well: the set bits of $x$ and $z$ still partition those of $y$.

### A. Why the even diagonals normally disappear

Let $s=x+z$ be even. Suppose every entry on diagonal $s-2$ is zero, taking missing diagonals as zero. Thus for both neighbors on diagonal $s-1$, membership means precisely that their corrected count $D$ equals one. We prove that $U(x,z)=0$ unless $e=1$ and $y=2^k-2$ for $k\ge2$.

If $e=1$, then $y$ is even, hence $r\ge1$. Only $r=1$ can leave a single admissible inner cut. This requires $y=2^k-2$. If $e=0$ and $C\ge2$, the word is excluded immediately. It remains to analyze $C=0,1$.

* **If $C=0$**, necessarily $x,z>0$, since a vanishing endpoint would allow an inner cut. Pascal's identity gives
  $f_{x-1}(t)=f_x(t)\mathbin{\mathrm{xor}} f_x(t-1)$.
  In the count for the left neighbor, every term weighted by $f_z(u)=1$ has $f_x(t)=0$. Thus $C_y(x-1,z)=C_{y-1}(x,z)=C_y(x,z-1)$. The identical-half corrections at the neighbors agree too. Indeed, if the left one is present then $s-1=y$ and $(x-1)\mathbin{\&}z=0$. We cannot have $x\mathbin{\&}z=0$, since $(t,u)=(z,x-1)$ would give a cut at the original entry. Subtracting one from $x$ removes its least set bit, fills all lower bits, and changes no higher bits. Consequently the only common bit of $x,z$ is the least set bit of each, so $x\mathbin{\&}(z-1)=0$ as well. The reverse implication is symmetric. Therefore the two neighbor memberships agree: their sum is zero or two.

* **If $C=1$**, $y$ is even. For odd $y$, odd $x,z$ would force $t,u$ both even, and even $x,z$ would give pairs of cuts by switching which low bit is 1. At even $y$ there are no identical-half corrections in the two neighbors. If $x,z$ are odd, reducing either one to its even predecessor changes no allowed cut: the other odd endpoint still forces both summands even. Hence both neighbors have count one. If $x=2a,z=2b,y=2q$, splitting the summands according to parity gives $C=C_q(a,b)+C_{q-1}(a,b)=1$. Neither $a$ nor $b$ can vanish because each summand would then be positive. The left neighbor has count $C_q(a-1,b)$. On expanding $f_{a-1}$ by Pascal's identity, the exclusive-or can be replaced by an ordinary sum inside this count: an overlap would make both $C_q(a,b)$ and $C_{q-1}(a,b)$ positive. The left neighbor therefore has count one, and the right neighbor does too. The original word cannot be Ulam.

This proves the asserted step, including $s=0$ where $C=y+1$. Induction finishes all gaps except $y=M-2$.

### B. The exceptional block, $y=M-2$, $M=2^k\ge4$

The induction just proved excludes all even $s<M-2$. For odd $s$ the raw counts for gaps $M-2$ and $M-1$ agree by the increment bijection in §4. For the latter gap the two summands $t,u$ are complementary in their low $k$ bits. With $x'=x\bmod M$ and $z'=z\bmod M$, each bit where $x',z'$ are both 1 makes a cut impossible, and each bit where both are 0 doubles the choices. Thus the raw count equals one exactly when $x',z'$ are complementary, equivalently $s\equiv M-1\bmod M$. In particular all odd diagonals below $M-2$ vanish as well.

1. At $s=M-2$ the exceptional correction $e=1$ occurs precisely for even $x,z$: their halves sum to $M/2-1$ and are complementary; odd $x,z$ share a low bit. For even $x,z$ the raw count is two, no neighbor is Ulam, and $D=1$. No other entries survive by A.
2. At $s=M-1$ the raw count is one with no correction. The odd coordinate can be decreased to reach an even-even pair on diagonal $M-2$. Hence every entry is excluded.
3. At $s=M$ with both coordinates positive, put $X=M-1-x,\ Z=M-1-z$. Then $X+Z=M-2$; the only possible submask pair summing to $M-2$ is $(X,Z)$ itself. There is no correction and no Ulam neighbor, so every such word is Ulam. At an endpoint, the coordinates are $0,M$ in some order, so every one of the $M-1$ inner splits is allowed and the word is excluded.
4. At $s=M+1$ two coordinates at least two give two Ulam neighbors. Coordinates $1,M$ give a Ulam neighbor and at least one inner cut (give the entire gap to the side with outer coordinate $M$). At an endpoint $0,M+1$, the low-bit constraint on the other side admits at least the two even choices 0 and 2 for its summand. All entries vanish.
5. At $s=M+2$ there are no Ulam neighbors and no identical correction. If the raw count were one, the count-one argument in A would give two neighboring **raw** counts equal to one. They have odd sum $M+1$, which is not congruent to $M-1\bmod M$ for $M\ge4$. Thus the raw count cannot be one on $M+2$, even when $M=4$. Applying step A to subsequent even diagonals now finishes the induction.

Finally for odd $s$ at this gap there are no Ulam neighbors except possibly at $M-1,M+1$, which were checked directly. Hence odd-$s$ Ulam entries are precisely the diagonals $s\equiv M-1\bmod M$ other than $s=M-1$. For the gap $M-1$ itself, all even diagonals vanish by A; at odd $s$ the same raw count criterion holds, with the identical split removing all entries at $s=M-1$ only. This proves the all-ones and paired exceptional cases used above. For the gap $1$, the same all-ones reasoning with $M=2$ applies.

## Appendix II. A digit recurrence, fluctuation bounds, and a cumulative exponent

This appendix counts the complete **weight-two** layer, not the entire language. No new hypotheses are required. The raw inner count $C_q(a,b)$ is defined in Appendix I, and $C_{-1}(a,b)=0$.

### II.1. Exact evaluation at arbitrary lengths

Among nonnegative triples $a+b+q=L$, let $R_L$ count those with $C_q=1$, and let $A_L^*,B_L^*$ count those with $(C_q,C_{q-1})=(1,0)$ and $(0,1)$ respectively. In this appendix only, suppress the stars and write $A_L,B_L$ for these counts, not the union of words in §1. Initialize $R_{-1}=0$, $(R_0,A_0,B_0)=(1,1,0)$. Then

$$
\begin{aligned}
(R,A,B)_{2j}&=(A_j+B_j+3R_{j-1},\ A_j+R_{j-1},\ 0),\\
(R,A,B)_{2j+1}&=(2R_j,\ 2A_j,\ 3B_j+R_{j-1}).
\end{aligned}
$$

To verify this, write the inputs as $(2a+i,2b+j',2q+\ell)$ with low bits $i,j',\ell$. Put $C=C_q(a,b)$ and $D=C_{q-1}(a,b)$. Splitting the summands into odd and even parts gives:

| Low bits of outer entries | Pair of raw counts for gap $2q$ and its predecessor | Pair for gap $2q+1$ and its predecessor |
|---|---|---|
| $00$ | $(C+D,2D)$ | $(2C,C+D)$ |
| $01$ or $10$ | $(C,D)$ | $(C,C)$ |
| $11$ | $(C,0)$ | $(0,C)$ |

For even total $2j$ the low bits sum to 0 or 2, leaving a smaller triple of total $j$ or $j-1$. For odd total $2j+1$ they sum to 1 or 3 with the same two options. Reading off the entries yields the two recurrences. Tracking $R_{j-1}$ along with $R_j,A_j,B_j$ suffices: at an even index $2j\ge2$ its predecessor is $2R_{j-1}$, and at $2j+1$ it is $R_{2j}$. Thus evaluation uses $O(\log L)$ integer operations by reading the input digits; this is not a constant-cost claim for arbitrary-size integers.

For $m\ge3$,

$$
T_{2m-1}=2R_{m-2}-m\, [m\text{ is a power of two}],\qquad
T_{2m}=T_{2m-1}+E_{2m}+J_{2m}.
$$

Indeed, at the odd length the gap must be even, $2q$, and the outer lengths have opposite parity, say $2a+1,2b$ in either order. Thus $a+b+q=m-2$, and the middle row of the table gives raw count $C_q(a,b)$. No identical-half correction occurs at odd length. By Appendix I the only discrepancy from the raw count-one criterion is when $y=M-2$ and $s=M-1$ with $M\ge4$ a power of two; these give $M$ exclusions at $m=M$. The second formula is §4.

### II.2. Cumulative count through a dyadic cutoff

For $k\ge1$ let
$$H_k=\frac{(4+\sqrt3)^k-(4-\sqrt3)^k}{2\sqrt3}.$$
Then

$$
\sum_{n=1}^{2^{k+1}}T_n=4H_k+(k-4)2^k-k+5 .
$$

For the proof put $P_k=\sum_{0\le j<2^k}R_j$ and $Q_k=\sum_{0\le j<2^k}(A_j+B_j)$. Since $R_{2^k-1}=2^k$, the recurrences give
$$
P_{k+1}=5P_k+Q_k-3\cdot2^k,\qquad
Q_{k+1}=2P_k+3Q_k-2\cdot2^k .
$$
Eliminating $Q_k$ yields $P_{k+2}=8P_{k+1}-13P_k+2^k$. With $P_0=1$ and $P_1=3$, this gives $P_k=2^k+H_k$ (take $H_0=0$).

In summing the paired formulas, the $R$ terms from $m=2,\ldots,2^k$ total $4(P_k-2^k)=4H_k$. The power-of-two subtractions sum to $-2(2^{k+1}-2)$, with $+2$ correcting the pair $T_3+T_4=2$ outside the formula's range. The $E$ terms sum to $3\cdot2^k-k-5$, by adding $M/2$ and $M-1$ for each $M=4,8,\ldots,2^k$. The $J$ terms sum to $(k-3)2^k+4$: for each bit length $d=3,\ldots,k$, there are $d-2$ choices of an internal zero, each contributing $2^{d-1}$. Adding the four expressions proves the displayed formula.

By monotonicity between successive dyadic cutoffs,
$$\sum_{n\le N} T_n=\Theta\!\left(N^{\log_2(4+\sqrt3)}\right),\qquad
\log_2(4+\sqrt3)\simeq2.51905.$$
The sum of $S_n$ through $2^k$ is $3^k$ by the binomial theorem, and the sum of $E_n$ through $N$ is $O(N)$. Thus the cumulative signed coefficient of §1 also has order $N^{\log_2(4+\sqrt3)}$ in absolute value and is negative. This concerns only the sparse union.

### II.3. Exact upper and lower limiting scales

$$\liminf_{n\to\infty}\frac{T_n}{n}=1,\qquad
\limsup_{n\to\infty}\frac{T_n}{n^2}=\frac18.$$

First, $R_j\ge A_j\ge j+1$ by induction using the recurrences. For non-dyadic $m$ this gives $T_{2m-1}\ge2m-2$. For dyadic $m\ge4$, §3 gives $T_{2m-1}=m^2/2+(\log_2m-3)m/2\ge2m-2$. Since $T_{2m}\ge T_{2m-1}$ and $T_{2^{k+1}+1}=2^{k+1}$ for $k\ge1$ by $R_{2^k-1}=2^k$, the first limit follows.

For the upper bound put $d_j=A_j+B_j-R_{j-1}$. Then $d_0=1$ and
$$d_{2j}=d_j-B_j,\qquad d_{2j+1}=2d_j-A_j,\qquad R_{2j}=4R_{j-1}+d_j.$$
Consequently $d_j\le1$ by induction. Put $W_m=R_{m-2}$ for $m\ge2$. If $r\ge3$ is odd, the total number of nonnegative triples bounds
$$
W_r=2R_{(r-3)/2}\le 2\binom{(r+1)/2}{2}=(r^2-1)/4 .
$$
It follows that $W_{2r}=4W_r+d_{r-1}\le r^2$. Further doublings cannot exceed the quadratic bound: $d_{2r-1}=2d_{r-1}-A_{r-1}\le2-r<0$, and repeated indices $i\mapsto 2i+1$ preserve negativity. Every non-dyadic $m\ge3$ therefore satisfies $W_m\le m^2/4$. The formulas of II.1 with $E_{2m}+J_{2m}=O(m)$ give the required upper bound for both lengths. At dyadic $m$ use §3 directly, which also supplies equality in the limit.

### II.4. Extra finite checks

The extended checker in §6 calls the auxiliary $B_j$ sequence G. It tallies all three sequences directly from uncorrected cut counts up through $j=254$, then tests their recurrence, the odd-length formula, the non-dyadic envelope, and the dyadic cumulative formula through length 512. It uses the integer recurrence $H_{k+2}=8H_{k+1}-13H_k$ to avoid rounding.

