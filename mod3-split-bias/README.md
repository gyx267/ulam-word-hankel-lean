# Modulo 3 bias from rejected Ulam concatenations

**Status.** AI generated this argument and the finite checks. The asymptotic equidistribution problem for binary Ulam words remains **open here**. The results are a criterion valid across lengths, a rate transfer and an obstruction to a triangle-inequality argument. There is no Lean formalization.

The [packing comparison](../mod3-packing-comparison) separates residue imbalance, local ineligibility and conflicts. We address the first term. Write $T_n$ for the number of Ulam words at length $n$ and $m_n$ for the smallest residue count. The goal is $(T_n-3m_n)/T_n\to0$.

## 1. A real bias and the product identity

A binary word is Ulam if and only if it is a letter or admits exactly one cut into two **distinct** Ulam words. Include leading zeros. Let $U_n$ denote these words at length $n$ and $[w]$ the integer represented by $w$. Put $\epsilon_n=n\bmod 2$, $\omega=\exp(2\pi i/3)$ and

$$
\chi_n(w)=\omega^{[w]+\epsilon_n},\qquad
b_n=\frac{1}{T_n}\sum_{w\in U_n}\chi_n(w).
$$

Call the residue $-\epsilon_n\bmod 3$ central. It is 0 at even lengths and 2 at odd lengths. Write $Y_n(w)=1$ for a noncentral word and 0 for a central word.

Complementation preserves membership by induction and conjugates the character since $2^n-1+2\epsilon_n\equiv0\pmod3$. Thus the two other classes have equal sizes. If $L_n$ counts the central words, then

$$
b_n=\frac{3L_n-T_n}{2T_n},\qquad
\frac{1}{T_n}\sum_{w\in U_n}Y_n(w)=\frac23(1-b_n).
$$

In particular $-1/2\le b_n<1$. Indeed $0^{n-1}1$ is always Ulam and noncentral. At length greater than one its only possible cut peels off its first zero, since a string of at least two zeros is never Ulam. Both claims follow by induction. The normalized loss $(T_n-3m_n)/T_n$ equals $b_n$ when $b_n\ge0$ and $-2b_n$ otherwise. Equidistribution is equivalent to $b_n\to0$.

For $n=i+j$ with $i,j\ge1$,

$$
\chi_n(uv)=\chi_i(u)^{(-1)^j}\chi_j(v).
$$

This follows from $[uv]=2^j[u]+[v]$ and $\epsilon_n=(-1)^j\epsilon_i+\epsilon_j$. On **all** ordered pairs in $U_i\times U_j$, including equal halves, the mean character is $b_i b_j$ by independence and reality. The proportion with $Y_n(uv)=1$ is

$$
p_{ij}=\frac23(1-b_i b_j)>0.
$$

## 2. Mark the cut and measure failure

Mark each candidate pair $(u,v)$ by its cut position $i$. It succeeds if the mark is the unique legal cut of $uv$. It fails if $u=v$ or another legal cut exists. An equal pair fails even when another cut makes its output Ulam. Different marks on one output count separately.

For each split let $F_{ij}$ count failed marks and $G_{ij}$ those failures with $Y_n(uv)=1$. For $n\ge2$ define

$$
s_{ij}=T_iT_j-F_{ij},\qquad
H_n=\sum_{i+j=n}p_{ij}s_{ij},\qquad
C_n=\sum_{i+j=n}(G_{ij}-p_{ij}F_{ij}),\qquad
R_n=C_n/H_n .
$$

All quantities on the right can be counted using strictly shorter languages and testing competing cuts. $H_n$ predicts the number of successful noncentral marks if selection preserves the initial fraction within each split. There is one success per Ulam word, so $\sum s_{ij}=T_n$ and $H_n>0$.

**Identity.** Put $a_n=\sum_{i+j=n}(s_{ij}/T_n)b_i b_j$. Then

$$
H_n=\tfrac23 T_n(1-a_n),\qquad b_n=a_n+(1-a_n)R_n. \tag{1}
$$

Indeed, within each split the total centered weight $Y_n-p_{ij}$ of all candidates is zero. Thus the failed sum is the negative of the successful sum, i.e. $C_n=H_n-\frac23T_n(1-b_n)$. This proves (1).

## 3. Equivalence without assuming a uniform gap from concentration

**Theorem.** $b_n\to0$ if and only if $R_n\to0$. For every fixed $\alpha>0$ the same equivalence holds for $O(n^{-\alpha})$ decay and for $o(n^{-\alpha})$ decay.

**Convergence.** If $b_n\to0$, then $a_n\to0$ since at least one child in every product has length at least $n/2$. Equation (1) gives $R_n\to0$.

Conversely suppose $R_n\to0$. Choose $N\ge2$ with $R_n\le1/3$ for all $n\ge N$ and set

$$
B=\max(1/2,|b_1|,\ldots,|b_{N-1}|)<1.
$$

The strict inequality uses the noncentral example at each finite length. We claim $|b_n|\le B$ for every $n$. Under the induction hypothesis $a_n\le B^2$. By (1),

$$
-\tfrac12\le b_n\le (1+2a_n)/3\le (1+2B^2)/3\le B,
$$

where the last inequality follows from $(2B-1)(B-1)\le0$. This proves the uniform gap. Since $-1/2\le a_n<1$,

$$
|b_n|\le B\max_{\lceil n/2\rceil\le j<n}|b_j|+\tfrac32 |R_n|.
$$

The limit superior $L$ of $|b_n|$ satisfies $L\le BL$, hence is zero. Normalizing by $H_n$ avoids assuming in advance that $H_n$ is comparable to $T_n$.

**Rates.** In the forward direction one child has length at least $n/2$, so $a_n$ inherits either rate from $b_n$. Apply $R_n=(b_n-a_n)/(1-a_n)$.

Conversely we already have $b_n\to0$ and the uniform bound $B<1$. Fix $\theta$ strictly between $B$ and 1. For a split with shorter side $s$ and longer side $j=n-s$, uniformly for sufficiently large $n$,

$$
|b_s|(n/j)^\alpha\le\theta .
$$

Indeed choose $K$ so that $|b_s|\le\theta 2^{-\alpha}$ for $s\ge K$. For $s<K$ use $B(n/(n-K))^\alpha\le\theta$ eventually. With $x_n=n^\alpha |b_n|$, (1) yields

$$
x_n\le\theta\max_{\lceil n/2\rceil\le j<n}x_j+\tfrac32 n^\alpha |R_n|.
$$

If the last term is bounded by $D$, induction bounds $x_n$ by the larger of a finite initial maximum and $D/(1-\theta)$. When the last term tends to zero, the limit-superior argument gives $x_n\to0$. This proves both claims.

## 4. An obstruction to taking absolute values

Let $V_n$ be the sum over failed marks of $|Y_n(uv)-p_{ij}|$. Let $P_n$ and $Q_n$ be the positive and negative masses of the failed centered weights, so $C_n=P_n-Q_n$ and $V_n=P_n+Q_n$.

**Proposition.** Along one infinite sequence of lengths,

$$
V_n>\tfrac{17}{10}T_n,\qquad
\min(P_n,Q_n)>\tfrac7{20}T_n .
$$

Consequently $V_n=o(H_n)$ is impossible since $H_n\le T_n$. Combining all failures for a given word before applying the triangle inequality does not help. Their signs depend only on $Y_n(w)$. The same holds after grouping by complementation and reversal, which preserve central status. Reversal multiplies the residue by $(-1)^{n-1}$ modulo 3.

**Proof.** For all candidate marks at split $(i,j)$, each sign has mass $p_{ij}(1-p_{ij})T_iT_j$. Write $W_n$ for the sum of these masses for one sign over all splits. Removing the $T_n$ successes costs at most $T_n$ in absolute mass and at most $T_n$ for either sign. Thus

$$
V_n\ge 2W_n-T_n,\qquad \min(P_n,Q_n)\ge W_n-T_n .
$$

Fix $i$ and put $q_i=m_i/T_i$. Holding the other word fixed, the map from the length-$i$ residue to the output residue is a permutation, whether the length-$i$ word comes first or second. Hence $q_i\le p_{ij}\le1-q_i$ and the same bounds hold for $p_{ji}$. Indeed each output class has conditional probability at least $q_i$. Therefore $p_{ij}(1-p_{ij})\ge q_i(1-q_i)$. For $n>2K$ the ends of the split range are disjoint, giving

$$
\frac{W_n}{T_n}\ge
2\sum_{i=1}^K q_i(1-q_i)\frac{T_i}{2^i}
\frac{t_{n-i}}{t_n},\qquad t_k=T_k/2^k .
$$

There is a single sequence $n\to\infty$ along which each fixed ratio $t_{n-i}/t_n$ has limit inferior at least 1. If $\liminf t_n=0$, use successive strict record lows of the positive sequence $t_n$. Otherwise take a subsequence converging to its positive limit inferior and use the definition of limit inferior for each shifted numerator.

Set

$$
S_K=\sum_{i=1}^K\frac{m_i(T_i-m_i)}{2^i T_i}.
$$

Along that sequence the lower limits of $V_n/T_n$ and $\min(P_n,Q_n)/T_n$ are at least $4S_K-1$ and $2S_K-1$, respectively. Rounding each of the first 23 nonnegative summands down to a multiple of $10^{-6}$ and adding gives $675413/10^6$. The finite calculation below thus certifies $S_{23}>27/40$. Both strict bounds follow eventually on the same sequence. The subsequence argument is what gives an infinite statement from a finite constant.

## 5. Replay and open step

From the repository root run

    python3 mod3-split-bias/check.py

Only the Python 3 standard library is needed. The script computes all three residue counts through 23 by ordered concatenation, evaluates the rational bounds exactly, and independently enumerates strings and failed marks through length 13 to check the identities. The algebra and subsequence argument above apply at arbitrary lengths. The script does not test a limit.

The missing estimate is $C_n=o(H_n)$. One stronger route groups marks by $2^k\le\min(i,j)<2^{k+1}$. Write $C_{n,k}$ for the **signed** sum in such a group. A bound

$$
\sum_k |C_{n,k}|=o(H_n)
$$

would suffice. The script prints this ratio for small lengths. The proposition rules out absolute values **before** cancellation across different central statuses. It leaves this grouped estimate open.

## 中文摘要

设 $b_n$ 是中心余数与另一个余数的人数差除以总词数。奇数长度的中心余数为 2，偶数长度为 0。按切分位置标记所有候选拼接，包含相同两半。用两段独立拼接时的非中心比例作基准，对失败标记求带符号偏差 $C_n$，以预测成功的非中心数 $H_n$ 归一化。

证明了 $b_n\to0$ 当且仅当 $C_n/H_n\to0$，且任意固定幂次的衰减率双向传递。另证沿无穷多个长度，失败标记的绝对偏差之和超过总词数的 1.7 倍。同一输出词、逐位取反或反转形成的组内无法消去这个损失。关键的跨类别相消估计仍未证明。此为 AI 完成的数学推导和有限核验，未经 Lean 形式化，主猜想仍未解决。
