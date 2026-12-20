# Signed binomial moments of legal cuts

**Status.** AI-generated mathematics and checks by OpenAI Codex. The identities and inequalities below hold at every indicated length. No bound tending to zero for the full signed bias is claimed. The modulo 3 conjecture remains open. These results have no Lean formalization.

We give a truncation in both the number of marked cuts and their span. Its two errors measure different phenomena, clusters of many cuts in a short interval and gaps in the ordered list of cuts. Summing all orders at a fixed span removes the cluster error exactly. The surviving terms have a two-cut formula using a common middle string.

## 1. Setup and ordinary truncation

The letters are Ulam. A longer word is Ulam iff exactly one cut has distinct Ulam factors. Keep leading zeros. For a binary word $w$ of length $n\ge3$, write $A(w)\subseteq\{1,\ldots,n-1\}$ for its legal cut positions, $k=|A(w)|$, and use the [shifted character](../mod3-split-bias)

$$
\chi(w)=\omega^{[w]+(n\bmod 2)},\qquad
\omega=e^{2\pi i/3},\qquad h(w)=\Re\chi(w)\in\{1,-1/2\}.
$$

Here $[w]$ is the binary value. Complementation conjugates the character and preserves membership. Thus $T_n b_n=\sum_{|w|=n}h(w)\mathbf1_{k=1}$, with $T_n=|U_n|$ and $b_n$ the mean character on $U_n$. Equidistribution is equivalent to $b_n\to0$.

For an integer $L\ge2$ the ordinary binomial truncation satisfies

$$
\sum_{r=1}^L(-1)^{r-1}r\binom{k}{r}
=\mathbf1_{k=1}+(-1)^{L-1}
\begin{cases}
k\binom{k-2}{L-1}& k>L,\\
0& k\le L.
\end{cases} \tag{1}
$$

Indeed $r\binom{k}{r}=k\binom{k-1}{r-1}$, and Pascal's identity telescopes the alternating partial sum. The error is potentially large on words with many cuts. Taking absolute values there loses the character cancellation.

## 2. A bound with separate span and order errors

Take an integer $D\ge1$. Let $N_{r,D}(A)$ count $r$-element subsets of $A$ whose last and first positions differ by at most $D$. Singletons have span zero. Define

$$
P_{D,L}(A)=\sum_{r=1}^L(-1)^{r-1}rN_{r,D}(A),
\qquad
Z_{D,L}=\sum_{|w|=n} h(w)P_{D,L}(A(w)).
$$

For $i\in A$ let $t_i=\#(A\cap(i,i+D])$. Set

$$
H_{D,L}(A)=\sum_{i:\ t_i\ge L}
\left[\binom{t_i-1}{L-1}+t_i\binom{t_i-2}{L-2}\right].
$$

If $k\ge2$, let $g_1,\ldots,g_{k-1}$ be the consecutive gaps. Put $a_j=\mathbf1_{g_j>D}$. Define

$$
G_D^+=a_1+a_{k-1}+\sum_{j=1}^{k-2}a_j a_{j+1},
\qquad
G_D^-=\sum_{j=1}^{k-2}
\mathbf1_{\{g_j,g_{j+1}\le D,\ g_j+g_{j+1}>D\}} .
$$

For $k=2$ the only gap is counted twice in the first expression. For $k\le1$ put both terms equal to zero. Write $G_D=G_D^+-G_D^-$ and $J_D=G_D^++G_D^-$.

**Theorem.** For every set of cut positions,

$$
P_{D,L}=\mathbf1_{k=1}+G_D+(-1)^{L-1}H_{D,L}. \tag{2}
$$

Consequently, with the sums below over **all** length-$n$ words,

$$
\begin{aligned}
T_n b_n &= Z_{D,L}-\sum_w h(w)G_D(A(w))
                       +(-1)^L\sum_w h(w)H_{D,L}(A(w)),\\
|T_n b_n-Z_{D,L}|&\le \sum_w |h(w)|\big(J_D(A(w))+H_{D,L}(A(w))\big). \tag{3}
\end{aligned}
$$

The two nonnegative bounds can be estimated separately,

$$
H_{D,L}\le (L+1)N_{L+1,D},\qquad
J_D\le \frac{2(n-2)}{D+1}. \tag{4}
$$

**Proof.** Group the marked subsets by their first cut $i$. Its contribution is

$$
\sum_{j=0}^{L-1}(-1)^j(j+1)\binom{t_i}{j}.
$$

The complete sum is $f(t_i)=\mathbf1_{t_i=0}-\mathbf1_{t_i=1}$. For $t_i\ge L$, splitting $j+1$ into its two terms and applying Pascal's alternating sum as in (1) gives exactly the signed summand of $H_{D,L}$. For $t\ge L$, dividing the bracket in $H_{D,L}$ by $\binom{t}{L}$ gives $L/t+L(L-1)/(t-1)\le L+1$. This proves the first bound in (4).

For $k\ge2$, summing $f$ gives

$$
k-2\#\{j:g_j\le D\}+\#\{j:g_j+g_{j+1}\le D\}
=2\sum_j a_j-\#\{j:g_j+g_{j+1}>D\}.
$$

The last count is the sum of $a_j+a_{j+1}-a_ja_{j+1}$ over adjacent gaps, plus $G_D^-$. This gives $G_D$ exactly. The cases $k=0,1$ follow directly. To bound $J_D$, charge each counted endpoint at most its gap divided by $D+1$ and each counted pair at most the sum of its gaps divided by $D+1$. Each gap is used at most twice, and their sum is at most $n-2$. This proves (2)–(4).

**Two useful choices.** If $D\ge n-2$, the gap term vanishes and (2) reduces to (1). If $L\ge D+1$, the cluster term vanishes regardless of the total number of cuts. In this latter case a word with at least three cuts and every consecutive pair of gaps summing to at most $D$ has zero error, however many cuts it has. Even an isolated large interior gap contributes nothing to $G_D^+$ when both neighboring gaps are short. The pointwise bound on $J_D$ alone need not be small after summing over $2^n$ words.

## 3. Two outer cuts and a conditional character estimate

First allow equal children, writing $A^*(w)$ for this raw set of cuts. All formulae in Section 2 are identities on sets. We will correct the raw signed polynomial for the distinct-child rule.

With two fixed outermost marks and $t$ other available cuts strictly between them, their combined coefficient is

$$
\psi_L(t)=\sum_{j=0}^{\min(t,L-2)}(-1)^{j+1}(j+2)\binom tj .
$$

For $L\ge D+1$ and outer span at most $D$ this is $-2$ if $t=0$, $+1$ if $t=1$, and **zero** if $t\ge2$, by the binomial theorem and its first derivative. Thus the full local expansion uses only consecutive cuts and cuts separated by one intervening cut.

Write the marked word as $xyz$, with lengths $a,d,c\ge1$ summing to $n$ and $d\le D$. For the two raw marks to occur we require

$$
x,xy\in U,\qquad yz,z\in U.
$$

Fix $y$. Group admissible $x$ by the set $I$ of offsets $1\le s<d$ for which $x\,\operatorname{pref}_s(y)\in U$. Group admissible $z$ by the set $J$ of offsets for which $\operatorname{suff}_{d-s}(y)\,z\in U$. For each class pair, $t=|I\cap J|$. Conditional on these sets the choices of $x,z$ are independent in the exact counting sense of a Cartesian product. Let $u_I,v_J$ be the class sizes, $X_I=\sum_x\chi(x)$ and $Y_J=\sum_z\chi(z)$ in the classes. Write $V^{[r]}=V$ for even $r$ and $\overline V$ for odd $r$.

The character of $xyz$ is $\chi(x)^{[d+c]}\chi(y)^{[c]}\chi(z)$ since $2\equiv-1\bmod3$. The entire signed contribution of this pair of classes is

$$
\psi_L(t)\Re\left(X_I^{[d+c]}\chi(y)^{[c]}Y_J\right). \tag{5}
$$

Let $W_{D,L}$ sum (5) over all $a,d,c,y,I,J$ as above. At $L=2$ the coefficient is constant, so one can sum over all masks before multiplying. Only the two extension conditions on each side are needed for the second moment.

There is a bound using only one side's **squared conditional bias**. For nonempty classes put $\rho_I=|X_I|/u_I$, $\sigma_J=|Y_J|/v_J$ and $\lambda=|\psi_L(t)|u_Iv_J$. Then

$$
|W_{D,L}|\le\sum\lambda\rho_I\sigma_J
          \le\sum\lambda\rho_I^2. \tag{6}
$$

Indeed Cauchy–Schwarz gives the geometric mean of two sums of squares. Reversal exchanges the sums, since it swaps the two outside words, reverses the middle, sends offsets to $d-s$, and preserves character-sum magnitude at a fixed length. For residue proportions $p_0,p_1,p_2$ within a class the squared bias is $(3\sum p_j^2-1)/2$. The signed formula (5) can be much sharper than (6).

The raw singleton contribution is $M_1^*=\sum_{a=1}^{n-1}T_a T_{n-a} b_a b_{n-a}$ by the product identity and complementation. For odd $n$ set $\Delta=0$. At $n=2m$ put

$$
\Delta=\sum_{v\in U_m} h(vv)\big[
P_{D,L}(A^*(vv))-P_{D,L}(A^*(vv)\setminus\{m\})\big].
$$

Only this central cut can have equal children, so the signed term in (3) is exactly

$$
Z_{D,L}=M_1^*+W_{D,L}-\Delta. \tag{7}
$$

For $L\ge D+1$ one even has $|\Delta|\le3T_m$. To see this, insert one cut in the complete local expression $\sum_i f(t_i)$. It contributes at most 1 in magnitude. Earlier cuts within distance $D$ change their terms by $-2$ at old count zero, by $+1$ at old count one, and by zero otherwise. Only the last two earlier cuts can have old count at most one, and at most one has count zero. Their combined change lies between $-2$ and 2. No asymptotic comparison of $T_m$ to $T_{2m}$ is assumed.

## 4. A limitation of fixed-order absolute tails

For the ordinary full-span truncation at a fixed $L\ge2$, put $p_i=T_i/2^i$. A necessary condition for $\sum_w |h(w)|H_{D,L}(A(w))=o(T_n)$ is

$$
\sum_{i=1}^N p_i\ \le\ (\sqrt{2L}+o(1))\sqrt N. \tag{8}
$$

Indeed, in every interval of $D+1$ consecutive positions containing $s$ cuts, at least $(s-L)_+$ of them have $t_i\ge L$ and each gives at least $L+1$ in $H_{D,L}$. Partition the positions into $\lceil(n-1)/(D+1)\rceil$ such blocks, allowing a shorter last block. For full span there is one block. Since $|h|\ge1/2$, the assumed small absolute remainder implies

$$
\sum_w k(w)\le L\,2^n+o(T_n).
$$

Counting the legal marks directly gives $\sum_w k(w)=\sum_{i=1}^{n-1}T_iT_{n-i}-e_n$, with $e_n=T_{n/2}$ for even $n$ and zero otherwise. Divide by $2^n$ and use $e_n/2^n\to0$ to get $\sum_{i=1}^{n-1}p_i p_{n-i}\le L+o(1)$. Summing through $2N$ includes the entire square $1\le i,j\le N$, which proves (8).

This conditional obstruction concerns absolute tail control only. It would rule out that fixed-order method if the density sum grew faster than $\sqrt N$. No such density growth is established here. A sufficient target in (3) is to find $D,L$ depending on $n$ for which both $|Z_{D,L}|$ and the absolute error bound are $o(T_n)$. Controlling the signed errors directly would also suffice. Neither estimate follows from the finite replay.

## Replay

The [checker](check.js) uses plain JavaScript with BigInt, for example via Node.js 18 or later from the repository root.

    node mod3-cut-moments/check.js

It enumerates marked subsets directly for all 512 cut sets on nine positions, nine spans and nine orders. It checks the single-cut bound by deletion, then builds the literal binary Ulam sets through length 11 and compares the signed expansion, mask products, square correction and energy inequalities by exact arithmetic. These checks are separate from the all-length derivations.
