# Averaging the signed cut-gap error at a fixed length

**Status.** AI-generated proof and tests by OpenAI Codex. We prove a cancellation identity for the average over cutoffs, and a nearly sharp obstruction to improving a wordwise bound by averaging on a dyadic scale. The signed full-language remainder has not been proved small. The modulo 3 conjecture remains open. There is no Lean formalization of these results.

## 1. Pairing over cutoffs

Use the [cut-moments definitions](../mod3-cut-moments). The letters are Ulam, and a longer binary word is Ulam if exactly one cut gives two distinct Ulam children. Write $A(w)$ for its set of legal cut positions, $m=|A(w)|$ and $g_1,\ldots,g_{m-1}$ for the consecutive gaps. Leading zeros count. Let $T_n=|U_n|$, $h(w)=\Re\omega^{[w]+(n\bmod2)}$ for $|w|=n$ and $\omega=e^{2\pi i/3}$, and let $b_n$ be the mean of $h$ on $U_n$.

At complete local order $L\ge D+1$ the excess over the unique-cut indicator is

$$
G_D(w)=2\sum_j \mathbf1_{g_j>D}
        -\sum_j \mathbf1_{g_j+g_{j+1}>D}.
$$

Both sums use only existing gaps, so $G_D=0$ for $m\le1$. Allow $D=0$ by the same formula, equivalently by counting just singleton marks. Define the **signed**, full-language normalized remainder

$$
R_n(D)=\frac1{T_n}\sum_{|w|=n} h(w)G_D(w).
$$

For integer cutoffs $u\le D<v$, $u\ge0$, set $f(x)=\max(0,\min(v,x)-u)$. Counting the cutoffs below each distance gives

$$
\sum_{D=u}^{v-1}G_D=2\sum_j f(g_j)-\sum_j f(g_j+g_{j+1}). \tag{1}
$$

Take $u=0,v=n-2$. Every distance in (1) is at most $n-2$, so $f$ is linear on the entire range in use. Only the first and last gaps survive. Equivalently, a pair of consecutive gaps $a,b$ contributes an extra $+1$ at $0\le D<\min(a,b)$ and $-1$ at $\max(a,b)\le D<a+b$ in the endpoint-plus-pairs formula. Translation by $\max(a,b)$ pairs these two intervals exactly, **on the same word**. This preserves its sign $h(w)$.

Put $e(w)=g_1$ if $m\ge2$ and 0 otherwise. Reversal exchanges the end gaps and preserves $h$ since the residue is multiplied by $(-1)^{n-1}$. If $m=2$ the same gap occurs twice. Thus with $Y_n=\sum_{|w|=n}h(w)e(w)$,

$$
T_n\sum_{D=0}^{n-3}R_n(D)=2Y_n. \tag{2}
$$

For the usual **positive** cutoffs put $M_n=\sum_{|w|=n} h(w)|A(w)|$. At $D=0$ we have $G_0=m-\mathbf1_{m=1}$, giving the following pointwise-in-length estimate for every $n\ge4$,

$$
\boxed{\quad
\frac1{n-3}\sum_{D=1}^{n-3}R_n(D)
=\frac{2Y_n-M_n}{(n-3)T_n}+\frac{b_n}{n-3}.
\quad} \tag{3}
$$

In particular the error in replacing this average by the first term is at most $1/(n-3)$. The averaged remainder tends to zero **if and only if** $2Y_n-M_n=o(nT_n)$. The estimate does not bound that main term.

Both numerator statistics use only shorter membership tests. More explicitly, by the [character product identity](../mod3-split-bias),

$$
M_n=\sum_{i=1}^{n-1}T_i T_{n-i} b_i b_{n-i}
 - \begin{cases}\sum_{x\in U_{n/2}}h(xx)& n\text{ even},\\0& n\text{ odd}.\end{cases}
$$

Indeed the first sum allows all marked concatenations. Complementation makes each factor's mean character real. The subtraction removes precisely the equal-child marks. For $Y_n$, the first gap counts the boundaries $1\le t\le n-2$ with exactly one cut at or before $t$ and at least one after $t$. This gives a one-sided event for studying the remaining signed sum.

These averages vary $D$ at a **single** length $n$. They furnish no claim of pointwise convergence in $D$, or of convergence from any average over lengths. To deduce equidistribution by averaging the expansion one must still control the corresponding average of the signed local polynomials as well as the remainder.

## 2. A dyadic obstruction including both signs

Take $q=2^s\ge2$, $k\ge3$ and $n=(k+1)q$. Let $\mathcal B$ consist of all $q^2$ words with one 1 among the first $q$ positions and one 1 among the last $q$ positions, and zeros elsewhere. For every $q\le D<2q$ we have

$$
\boxed{\quad
\sum_{w\in\mathcal B}h(w)G_D(w)=(2-k)\frac{q(q-2)}8 .
\quad} \tag{4}
$$

In fact $G_D(w)$ is constant across this entire cutoff interval for each word of the class. So (4) holds for any average with real weights summing to one, even if the weights are chosen separately for each word. For $q\ge4$ the signed mean per word has magnitude at least $(k-2)/16$.

There is also a near-optimal bound for the entire length-$n$ cube. Let the infimum range over common real weights on $q\le D<2q$ summing to one. Then

$$
\frac nq-3\ \le\
\inf_{\lambda}\max_{|w|=n}
\left|h(w)\sum_{D=q}^{2q-1}\lambda_D G_D(w)\right|
\ \le\ \frac{n-2}{q}. \tag{5}
$$

For the upper bound choose uniform weights. The function $f$ in (1) satisfies $0\le f(x)\le x/2$ for $u=q,v=2q$. Each of the two nonnegative sums being subtracted is at most $\sum_j g_j\le n-2$, so the difference in absolute value divided by $q$ is at most $(n-2)/q$. The lower bound will follow from a single central word in (4).

## 3. Proof of the obstruction

We use the single-one test $0^a1\,0^b\in U$ iff $a,b$ have no common set bit. For completeness, only a zero at either end can be peeled when $a,b>0$. The two children tests give exclusive OR, with value 1 along the axes. Pascal's recurrence therefore gives $\binom{a+b}{a}\bmod2$. Over the field of two elements, expanding $(1+x)^{a+b}$ as a product of $1+x^{2^j}$ over set bits of $a+b$ gives the no-carry test.

**Eliminating endpoint cuts.** Consider

$$
W(A,B,C)=0^A1\,0^B1\,0^C,\qquad 0\le A,C<q,\quad B\ge2q.
$$

A cut separating the ones after $j$ of the middle zeros is legal exactly when $A$ and $j$ have no common set bit and $C$ and $B-j$ have no common set bit. Its children cannot be equal, since equality would require $B=A+C$. The tests depend only on $j\bmod q$. Any successful residue occurs at least twice in $0\le j\le B$. Thus either at least two such cuts work or none does.

No $W(A,B,C)$ in this range is Ulam. Induct on $A+C$. Any cut not separating the ones must peel off a single outside zero to be legal, since a longer constant child is not Ulam. If such a zero exists its deletion gives a non-Ulam word by induction. This also proves that the separating cuts are the entire legal cut set. A cut peeling a 1 when $A=0$ or $C=0$ is already a separating cut.

**Positions in the block.** Parametrize $\mathcal B$ by $0\le u,v<q$ and take

$$
A=q-1-u,\quad B=(k-1)q+u+v,\quad C=q-1-v .
$$

Write $i=j\bmod q$ and $l=(B-j)\bmod q$. The tests say that $i$ is a submask of $u$ and $l$ is a submask of $v$, meaning every set bit on the left is set on the right. The choice $i=u,l=v$ supplies cuts at $q,2q,\ldots,kq$.

If $u+v<q$, then $i+l\equiv u+v\bmod q$ and $i+l\le u+v$ force $i=u,l=v$. These are exactly the $k$ displayed cuts. Their gaps are $q$ and each consecutive pair sums to $2q$, giving $G_D=2-k$ throughout the interval.

If $u+v\ge q$, there are submasks $x$ of $u$ and $y$ of $v$ with $x+y=q$. To see this, take the multiset of the powers of two in both inputs, retaining multiplicities. Repeatedly merge two equal powers below $q$ into their sum until $q$ appears. Stopping without $q$ would leave distinct powers below $q$ totaling at most $q-1$. Tracing back the merged copies gives $x,y$, both positive because $u,v<q$.

Take $i=u-x,l=v-y$. These are submasks as required. The values $j=u-x+tq$ for $0\le t\le k$ all work, since $B-j=(k-t)q+v-y$. This supplies a second grid at $q-x,2q-x,\ldots,(k+1)q-x$, interlacing the first. Every consecutive pair of gaps of the combined grid sums to $q$. Additional cuts cannot increase the maximum two-gap span inside the grid. Nor can the two ends cause a larger span, since the first two displayed cuts lie at or before $q$ and the last two at or after $n-q$. Hence $G_D=0$ for $D\ge q$ in this case.

**Signed count.** The two ones are at positions $q-u$ and $kq+1+v$. At even length they give $h=1$ for $u+v$ even and $h=-1/2$ otherwise, by $2\equiv-1\bmod3$. In the triangle $u+v<q$, writing $q=2p$, the counts are $p^2$ and $p(p+1)$ respectively. Thus the score sum is $q(q-2)/8$. This proves (4). At $u=v=0$ the score is 1 and the magnitude of $G_D$ is $k-2=n/q-3$ for every cutoff in the interval, proving (5).

**Scope.** The obstruction rules out a uniform wordwise improvement to $o(n/q)$ by dyadic averaging as $n/q$ grows. The signed sum also survives within the entire specified block. Nevertheless its absolute contribution after division by $T_n$ is at most $nq/(8T_n)$, which tends to zero by the [existing exponential lower bound](../growth). It does not refute cancellation in the full language.

## Replay

The [plain JavaScript checker](check.js) can be run from the repository root with Node.js 18 or later.

    node mod3-gap-averages/check.js

It checks the interval identity on every subset of nine cut positions, then checks the signed full-language identities at lengths 4 through 12. It computes the block examples by literal distinct-cut recursion, independently of the grid description. Finite cases use $q=2,4,8,16$ and $k=3,4,5$. The proofs above are independent of the replay range.
