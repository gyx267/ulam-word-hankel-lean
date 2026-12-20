# What can pooling the two endpoint bits cancel?

**Status.** AI-generated mathematics and tests by OpenAI Codex. This is a full-language obstruction to an absolute-value argument for one-bit cuts. It does not prove or disprove the signed condition (F) or equidistribution modulo 3. No Lean formalization is claimed.

For each right-hand one-bit cut, keep the middle $n-2$ bits fixed and pool both choices at **each** end before taking absolute values. Use reversal to count the other orientation. We prove two bounds for this method.

* The resulting absolute sum $A_n$ is within a factor 54 of the absolute sum $B_n$ taken separately for each long word, at **every** length $n\ge3$.
* If $w_n$ is the fraction of length-$n$ Ulam words with shorter side 1 and $E_n$ is their signed error in [(F)](../mod3-short-side), then for $n\ge4$,

$$
48 A_{n+1}+\frac43 w_{n+1}|E_n|\ \ge\ w_n w_{n+1}. \tag{1}
$$

Thus $A_n\to0$ would require $w_n w_{n+1}\to0$. If (F) holds for shorter side 1 and the product is bounded away from zero along a subsequence, **both signs must have nonvanishing mass across different interiors** there at the second length. We do not assume or prove such a subsequence exists.

## 1. The signed quantity being grouped

Use the [one-bit conventions](../mod3-one-bit-contexts). The letters are Ulam and a longer word is Ulam iff exactly one cut gives two distinct Ulam children. Let $U_m$ be this set at length $m$ and $T_m=|U_m|$. A word $v$ is central if its binary value, retaining leading zeros, satisfies $[v]+(|v|\bmod 2)=0\bmod 3$. Its score $h(v)$ is 1 for central words and $-1/2$ otherwise. Write $b_m$ for the mean over $U_m$.

For $n=m+1\ge3$, a right attempt consists of $v\in U_m$ and a bit $a$. Write $I(v,a)=\mathbf1_{va\in U_n}$. The cut after $v$ is legal, so success means there is no other legal cut. Let $d(v)=\sum_a I(v,a)$, $M=\sum_v d(v)$ and $\alpha=M/(2T_m)$. Reversal preserves membership by induction on cuts, and preserves centrality since it multiplies the residue by $(-1)^{m-1}$ at length $m$. Right and left successes are disjoint and interchanged by reversal, giving $w_n=2M/T_n=4\alpha T_m/T_n$.

Use the two terms of [formula (2)](../mod3-one-bit-contexts) with the degree centered before grouping. For a noncentral word with $d(v)=1$, put $t(v)=1$ if its successful output is central and $-1$ otherwise. Put $t(v)=0$ in every other case. Define

$$
R(v)=\sum_{a=0}^1 (I(v,a)-\alpha)\,2h(va)
    =-(d(v)-2\alpha)h(v)+\tfrac32 t(v).
$$

A central word has two noncentral outputs and every other word has one of each kind, proving the equality. In the notation of the shorter-side note, $E_n=E_{n,1}$. Indeed

$$
T_n E_n=\sum_v R(v)
       =-\sum_v d(v)(h(v)-b_m)+\tfrac32\sum_v t(v)
       =\sum_{w\in S_{n,1}}(h(w)+b_m/2),
$$

where $S_{n,1}$ contains both orientations. The factor of two in $R$ accounts for reversal.

For each binary string $z$ of length $m-1$, take the group $V_z=\{v\in U_m:v=0z\text{ or }v=1z\}$. Its attempts have the same interior $z$. Define

$$
A_n=\frac1{T_n}\sum_z\left|\sum_{v\in V_z} R(v)\right|,
\qquad
B_n=\frac1{T_n}\sum_{v\in U_m}|R(v)|.
$$

Thus $|E_n|\le A_n\le B_n$. These quantities allow cancellation over the last bit and include failed attempts via the centering term. The result concerns this specific grouping after reversal. A grouping that also merges $z$ with its reversal, or moves the centering correction between groups, can change the absolute sum.

## 2. A counting constraint on the interiors

Write $Q_m$ for the fraction of $U_m$ that is noncentral. Let $N_i$ count interiors with exactly $i$ noncentral members in $V_z$, for $i=1,2$. Then

$$
N_2\le N_1,\qquad N_1\ge Q_m T_m/3. \tag{2}
$$

**Proof.** The first part uses only closure of $U_m$ under reversal. Just as for right extensions, a central string has two noncentral left extensions, while a noncentral string has exactly one. This follows by reversal, or by reducing the two values modulo 3.

Suppose $V_z$ has two noncentral members. Then $z$ is central. Remove its last bit to obtain $y$. Among the two prefixes $0y,1y$ of the members of $V_z$, exactly one is noncentral. Indeed $y$ cannot be central since it extends to the central $z$, and therefore has exactly one noncentral left extension. If $y$ is empty, the original case cannot occur since no one-letter $z$ is central.

Call that unique noncentral prefix $x$. At least one noncentral member of $U_m$ has prefix $x$, and at most one can since $x$ is noncentral. Thus different doubletons give different such prefixes, as the unique noncentral word with that prefix recovers $z$. Reversing the prefixes gives an injection into the interiors counted by $N_1$. Now $Q_m T_m=N_1+2N_2$. This proves (2).

## 3. An integer obstruction and a two-sided comparison

Each nonempty group has residual $J_z-\alpha K_z$, where $J_z$ is the sum of $2h(va)$ over its successes and $K_z$ the sum over all its attempts. Both are integers. Each central $v$ contributes $-2$ to $K_z$, and each noncentral one contributes 1. There cannot be two central members since $0z$ and $1z$ have different residues. Hence $|K_z|=1$ precisely in the groups counted by $N_1$, and $|K_z|=2$ in every other nonempty group.

Put $\delta=\min(\alpha,1-\alpha)$ and let $P_m$ be the fraction of $U_m$ with $d(v)\ne1$. Distance to the nearest integer and (2) imply

$$
A_n \ \ge\ \frac{\delta N_1}{T_n}
      \ \ge\ \frac{T_m}{T_n}\frac{\delta Q_m}{3}. \tag{3}
$$

Two further bounds cover all possible success rates.

* For $\delta\le1/3$, the distance of $2\alpha$ from the nearest integer is at least $\delta$. There are at least $T_m/2$ nonempty groups. Thus $A_n\ge(T_m/T_n)\delta/2$.
* For $\delta\ge1/3$, at most $2Q_m T_m$ contexts belong to groups containing any noncentral member. All other contexts are central singletons, and if $d(v)\ne1$ their residual magnitude $|d(v)-2\alpha|$ is at least $2/3$. Adding these disjoint contributions to (3) gives

$$
A_n\ \ge\ \frac{T_m}{T_n}
\left(\frac{Q_m}{9}+\frac23(P_m-2Q_m)_+\right)
\ \ge\ \frac{T_m}{T_n}\frac{Q_m+P_m}{27},
$$

where $x_+=\max(x,0)$.

For comparison,

$$
B_n\ \le\ \frac{T_m}{T_n}\min\{8\delta,\ 2(P_m+Q_m)\}.
$$

Indeed the sum of $|I-\alpha|$ over all attempts is $4T_m\alpha(1-\alpha)$, and $|2h|\le2$. For the other bound, the mean of $|d-1|$ is $P_m$, so $|2\alpha-1|\le P_m$ and the mean of $|d-2\alpha|$ is at most $2P_m$. The mean of $|t|$ is at most $Q_m$. These estimates on $R$ prove the upper bound. Combining the cases yields

$$
A_n\le B_n\le54 A_n. \tag{4}
$$

In particular the two absolute sums vanish under exactly the same asymptotic conditions. No optimality of 54 is claimed.

## 4. Why adjacent lengths matter

Two facts use the actual one-bit success events. First, the number of noncentral successes in $S_{n,1}$ is at most $Q_n T_n$. Since $b_{n-1}\ge-1/2$,

$$
E_n\ge \tfrac34 w_n-\tfrac32 Q_n,\qquad
Q_n\ge \tfrac12 w_n-\tfrac23|E_n|. \tag{5}
$$

Second, let $\beta$ be the right success rate from length $n$ to $n+1$. For $n\ge4$ each right success $v=xa$ at length $n$ forbids the next attempt with the opposite bit $1-a$. The cut $x\mid a(1-a)$ is legal because $x$ is Ulam, the unequal pair of bits forms a Ulam word, and $|x|=n-1>2$. It competes with $v\mid (1-a)$. This supplies at least $w_n T_n/2$ distinct failures among $2T_n$ attempts. Consequently

$$
1-\beta\ge w_n/4. \tag{6}
$$

If $0<\beta\le2/3$, then $\min(\beta,1-\beta)\ge\beta/2$. Applying (3) at length $n+1$ gives

$$
A_{n+1}\ge w_{n+1}Q_n/24
\ge w_n w_{n+1}/48 - w_{n+1}|E_n|/36
$$

by (5). If $\beta>2/3$, the first case of Section 3 and (6) give

$$
A_{n+1}\ge(1-\beta)T_n/(2T_{n+1})
\ge w_n w_{n+1}/32.
$$

For $\beta=0$ the product is zero. This proves (1) in all cases.

The normalized positive and negative masses of the grouped residuals have minimum $(A_{n+1}-|E_{n+1}|)/2$. Thus on any subsequence with $w_n w_{n+1}\ge c>0$ and $E_n,E_{n+1}\to0$, each mass has lower limit at least $c/96$. This quantifies the cancellation needed between interiors. The lower bound is conditional on the product of the one-bit weights. It gives no lower bound on the signed error itself.

## Finite replay

The script runs as plain JavaScript with BigInt and console output. From the repository root, one option is Node.js 18 or later with no extra packages.

    node mod3-one-bit-interiors/check.js

The [checker](check.js) tests the injection for all 1,024 reversal-closed subsets of length four, builds the literal Ulam sets through length 15, and checks the identities and inequalities by integer arithmetic. The general claims follow from the proofs above, independently of how large a finite test is run.
