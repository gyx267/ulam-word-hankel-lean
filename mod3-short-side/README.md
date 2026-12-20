# The shorter side of the unique Ulam cut

**Status.** AI-generated mathematics and finite checks. The full-language modulo 3 conjecture remains **open**. This note proves a conditional tail criterion, an obstruction to estimating complement pairs separately, and an exact cut distribution in the two-one layer. These new statements have no Lean formalization.

## 1. A success-only identity

Use the [split-bias conventions](../mod3-split-bias). Both letters are Ulam. A longer word is Ulam if and only if exactly one cut has distinct Ulam children. Keep leading zeros. Let $U_n$ be the length-$n$ words, $T_n=|U_n|$ and

$$
h(w)=\begin{cases}1 & [w]\equiv -(n\bmod 2)\pmod 3,\\
-1/2 & \text{otherwise},\end{cases}
\qquad b_n=T_n^{-1}\sum_{w\in U_n}h(w).
$$

Here $[w]$ is the binary value and the first case is called central. Complementation exchanges the other classes, so $b_n\to0$ is equivalent to equidistribution. Also $|b_s|<1$ at each finite length, since the Ulam word consisting of zeros followed by a single 1 is noncentral. The mean of $h(uv)$ on all pairs of Ulam children of lengths $i,j$, including equal pairs, is $b_i b_j$ by the product identity in the linked note.

Let $S_{n,s}$ consist of successful words whose unique cut has shorter side $s$, counting a tie once. Define

$$
w_{n,s}=\frac{|S_{n,s}|}{T_n},\qquad
D_{n,s}=\frac{1}{T_n}\sum_{w\in S_{n,s}}h(w),\qquad
E_{n,s}=D_{n,s}-w_{n,s}b_s b_{n-s}.
$$

Use zero for empty bins and take all sums over valid indices. The weights sum to 1 for $n\ge2$. If $C_{n,s}$ denotes the earlier signed failed-mark sum restricted to this bin, then

$$
E_{n,s}=\frac{3C_{n,s}}{2T_n}.
$$

Indeed the centered noncentral indicator on each mark is $-\frac23(h(uv)-b_i b_j)$, and it sums to zero over all marks at a given split. Consequently for every cutoff $K$,

$$
b_n=\sum_{s\le K}w_{n,s}b_s b_{n-s}
    +\sum_{s\le K}E_{n,s}+D_{n,>K},\qquad
D_{n,>K}=\sum_{s>K}D_{n,s}. \tag{1}
$$

The tail in (1) is the **raw signed mass of successful words**, without subtracting any prediction.

## 2. A necessary escape of biased mass

Assume for this section that

$$
E_{n,s}\longrightarrow0\quad\text{for each fixed }s. \tag{F}
$$

This uses total-word normalization. Bins of vanishing mass already satisfy (F). We have not proved (F) for the full language.

**Theorem.** Under (F), equidistribution is equivalent to

$$
\lim_{K\to\infty}\limsup_{n\to\infty}|D_{n,>K}|=0. \tag{T}
$$

In fact, if $L=\limsup |b_n|>0$, choose a subsequence on which $b_n\to\sigma L$ for $\sigma\in\{-1,1\}$ and every $w_{n,s}\to\lambda_s$. Such a refinement exists by diagonal extraction. Put

$$
\tau=1-\sum_s\lambda_s,\qquad
\gamma=\sum_s\lambda_s(1-|b_s|).
$$

The sums are well-defined since every finite partial sum of the $\lambda_s$ is at most 1. For every fixed $K$, along that same subsequence,

$$
\liminf \sigma D_{n,>K}
\ \ge\ L\left(1-\sum_{s\le K}\lambda_s|b_s|\right)
\ \ge\ L(\tau+\gamma)>0. \tag{2}
$$

In particular $\tau\ge L(\tau+\gamma)$, so **some mass must escape every fixed cutoff**. If $\sigma=-1$ the left side of this last bound can be sharpened to $\tau/2$.

**Proof.** Apply (1). Each fixed shift satisfies $\limsup |b_{n-s}|\le L$, and the finite sum of errors tends to zero by (F). This gives (2), since either $\tau>0$ or some $\lambda_s>0$ and $|b_s|<1$. The tail has absolute mass bounded by $\sum_{s>K}w_{n,s}$ and its negative part by half that quantity. Take the subsequential limit at fixed $K$, then send $K$ to infinity. This proves the escape bounds and rules out (T) when $L>0$. Conversely, if $b_n\to0$ then (1) and (F) give $D_{n,>K}\to0$ for every fixed $K$.

**Implications.** Tightness of the unsigned shorter-side distribution would imply (T). The signed condition allows a large tail with cancellation. No uniform bound on $|b_s|$ strictly below 1 was assumed. If $\lambda_1>0$, (2) forces the escaping mass to have aligned bias at least $L(1+\lambda_1/(2\tau))$ per unit of escaping mass, in the iterated lower-limit sense. This follows from $b_1=-1/2$.

## 3. Why independent child complements are too small a group

At each ordered split, group candidate pairs by independently complementing either child. Keep only successful marks from each group $G$. Ignore empty groups. Put

$$
A_n=\frac1{T_n}\sum_G\left|\sum_{(u,v)\in G\text{ successful}}
\big(h(uv)-b_i b_j\big)\right|,\qquad
\delta_n=\max_{i+j=n}|b_i b_j|.
$$

Then

$$
A_n\ge(1-b_n)/3-\delta_n. \tag{3}
$$

Each four-element group has two or four successes, since simultaneous complementation preserves the marked success event. Each simultaneous-complement pair has a single value of $h$. The success mean $z$ in the group therefore belongs to $\{-1/2,1/4,1\}$. On these three values $|z|\ge(1-z)/3$. Subtracting the product prediction costs at most $\delta_n$ per success. Summing proves (3).

Under equidistribution $\delta_n\to0$ since one child has length at least $n/2$, so $\liminf A_n\ge1/3$. More strongly, the attempt to prove the earlier criterion by showing $2T_n A_n/(3H_n)\to0$ is impossible without any hypothesis. Indeed that bound would force $|C_n|/H_n\to0$ by the triangle inequality and hence equidistribution by the [split-bias theorem](../mod3-split-bias), contradicting (3) since $H_n\le T_n$.

For shorter side 1 there is also a direct fixed-context obstruction. Fix the ordered split and the entire long word. Among the one or two successful letter choices in a nonempty cell the same three means are possible. Each such cell therefore contributes at least $(1/4-|b_1b_{n-1}|)$ times its successful size to the absolute error. Even under equidistribution, a proof of (F) this way would require $w_{n,1}\to0$ or cancellation between contexts.

## 4. Exact failure of a layer-uniform tail bound

Here we restrict to the length-$n$ Ulam words with **exactly two ones**. Take $n=2M$, $M=2^k$, $k\ge2$. Let $B_n(j)$ count these words with unique cut after position $j$, $1\le j<n$. Put $d=2^{v_2(j)}$, the largest power of two dividing $j$.

**Cut histogram.**

$$
B_n(j)=\begin{cases}
0 & j\text{ odd},\\
d(d+2)/4-\mathbf 1_{j=M} & j\text{ even}.
\end{cases} \tag{4}
$$

All central words in this layer split at $M$, and there are exactly $M-1$ of them.

**Inputs from this repository.** Write a word as $0^x10^y10^z$. We use the following existing statements. The [two-one proof note](../two-one-counts/proof-note.md) gives the earlier classification background and attribution.

* [SingleOne.lean](../two-one-counts/SingleOne.lean), theorem **literal_single_one_disjoint**. The single-one word $0^a10^b$ is Ulam exactly when $a,b$ have disjoint set bits.
* [EvenBaseline.lean](../two-one-counts/EvenBaseline.lean), **even_baseline**. An odd gap $y$ and even $x+z$ exclude membership, since an odd gap is never a special gap.
* [ExceptionalDiagonals.lean](../two-one-counts/ExceptionalDiagonals.lean), **gap_center**. At gap $M-2$ and $x+z=M$, membership holds exactly for $x,z>0$.
* [CompletedLiteralBridge.lean](../two-one-counts/CompletedLiteralBridge.lean), **exact_literal_at_dyadic**. The total number is $B_n=(M^2+(k-1)M)/2-1$.

**Proof of (4).** For even $j$, choose odd $1\le y<d$ and $t+u=y$ with $t,u\ge0$. Set

$$
x=j-1-t,\qquad z=n-j-1-u .
$$

Both are nonnegative because $d$ divides both side lengths. The cut with children $0^x10^t$ and $0^u10^z$ is valid except for equal children. Indeed the low bits modulo $d$ of $x,z$ are the respective complements of $t,u$. The single-one criterion holds. At any cut between the ones with $t'+u'=y$, both new indices are below $d$, so valid membership forces $t'$ to be a bit submask of $t$ and $u'$ of $u$. The sum forces equality in both. A cut outside the ones could only remove a single zero. The remaining odd-gap word would have even outside sum, excluded by **even_baseline**. Equal children occur exactly when $j=M$ and $y=M-1$, in which case all $M$ choices are omitted.

Thus this construction gives $\sum_{y<d,\ y\text{ odd}}(y+1)=d(d+2)/4$ words per even position before the omission. All are noncentral because the ones are separated by an even position difference. Distinct choices give distinct words, since the cut is unique and the parameters can be read from it.

Now add the $M-1$ words with $y=M-2$ and $x+z=M$, $x,z>0$. They are Ulam by **gap_center** and central by the odd position difference. Both length-$M$ halves contain one 1 and are Ulam by the single-one criterion, since the zero counts on each side of that 1 sum to $M-1$. The halves are different because their ones have distance $M-1$. Hence the unique cut is the midpoint. This replaces the omitted $M$ choices by $M-1$.

For each $d=2,4,\ldots,M$ there are $M/d$ positions with that exact power of two. Summing our constructed counts gives

$$
\sum_{v=1}^k \frac M{2^v}\frac{2^v(2^v+2)}4 -1
=\frac{M^2+(k-1)M}{2}-1.
$$

This exhausts the known total, proving (4) including the absence of odd cuts.

### Consequences for the shorter side

For a uniformly chosen word in this layer let $J$ be its cut. For $1\le K<M$,

$$
\Pr(\min(J,n-J)\le K)\le16(K/n)^2 .
$$

Indeed $d(d+2)/4\le d^2/2$ for $d\ge2$, and at most $K/d$ positions up to $K$ have that value of $d$. Summing the powers of two up to $K$ gives at most $2K$, so the two ends together contribute at most $2K^2$ words. Divide by $B_n\ge n^2/8$. Thus **every sublinear window misses a fraction tending to 1** in this layer, while $\Pr(J=M)\to1/2$.

More precisely, $J/n$ converges in total variation to the law assigning mass $2/4^r$ to each reduced odd numerator over $2^r$ in $(0,1)$, $r\ge1$. Level $r$ has total mass $2^{-r}$. For $1\le r\le k$, division of (4) by $n^2/8$ gives each such atom its limiting mass plus $4/n^2$ times $d$ minus $8/n^2$ at the midpoint. The extra mass per level is at most $2/n$, and the absent levels carry $2/n$. Renormalizing to $B_n$ costs at most $2(k-1)/n$ in the sum of absolute differences. Halving the resulting bound gives total variation at most $2k/n$.

### A fixed-short-side strengthening that fails

Restrict the candidate pairs at an even cut $j$ to children with exactly one 1 each. Each even-length child has equally many words with values 1 and 2 modulo 3. Indeed in $0^a10^b$, the disjoint bits of $a,b$ partition those of the odd length-minus-one. Moving its low bit exchanges the two parities of $b$. Hence independent pairs are noncentral with probability $1/2$. At each fixed even $j$ and all sufficiently large dyadic $n$, (4) gives a nonempty success set and every success is noncentral. The conditional success proportion differs from the candidate proportion by **exactly $1/2$**. This also holds for the reflected cut.

This refutes both a tightness claim uniform over weight layers and a conditional decorrelation claim uniform over child weights. It does **not** refute (F) or (T) for the full language. The whole layer has only quadratic size at these lengths, while the [full-language growth bound](../growth/README.md) is exponential.

## Replay and open problem

From the repository root run

    python3 mod3-short-side/check.py

The Python 3 standard-library script verifies the full-language identities for every cutoff through length 13. Separately it enumerates all words with at most two ones by literal cuts through length 128 and checks (4), the central count, the window bound and the total variation estimate at each applicable dyadic length. These are finite tests. The deductions for unbounded lengths above use the stated mathematical arguments.

**Open targets.** Prove (F) after aggregating different long contexts. Then control the signed success tail in (T), or rule out the amplified tail required by (2). Neither the fixed-side cancellation nor tightness of the full shorter-side distribution has been established here.

## 中文摘要

唯一切分按较短侧长度分组后，若每个固定短侧的选择误差除以全体词数都趋零，则等分布等价于成功切分的长尾带符号偏差趋零。无需预先假设长尾词数占比趋零。独立取反两个子词后逐组取绝对值仍无法完成证明。

另证在恰含两个 1 的词层内，沿二次幂长度，中点切分占比趋于一半，任何次线性的短侧窗口捕获的比例都趋零。按子词重量分别要求条件相消也有反例。这些结论仅排除相应的加强版，不能推断全体 Ulam 词的长尾行为或否定等分布。
