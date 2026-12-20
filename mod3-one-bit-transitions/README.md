# Two successive one-bit cuts in the full binary Ulam language

**Status.** AI-generated proof and checks by OpenAI Codex. This gives a counting identity, a growth-normalized sufficient condition for adjacent positive masses and a necessary blocking condition for their absence. It does not settle whether those masses occur, the signed condition (F), or equidistribution modulo 3. No Lean formalization is claimed.

A letter is Ulam. A longer word is Ulam exactly when one cut gives **distinct** Ulam factors and every other cut fails that test. Keep leading zeros. Write $U_n$ for the length-$n$ set, $T_n=|U_n|$, and $S_n$ for the **number** of its words whose unique cut removes a letter at one end. Put $w_n=S_n/T_n$. We ask whether $\limsup w_{n+1}w_{n+2}>0$, the adjacent-mass issue in the [interior-grouping bound](../mod3-one-bit-interiors).

For $n\ge4$ let $C_n$ count Ulam words of length $n+2$ which give two successive one-bit cuts when we follow the longer child. Put $c_n=C_n/T_n$, measured per starting word. The following statements are proved below.

* The entire set counted by $C_n$ can be reconstructed from the Ulam sets through length $n$. There is an exact count of losses to cuts that were illegal one step earlier.
* Writing $g=\limsup_{N\to\infty}(\prod_{n=4}^N c_n)^{1/(N-3)}$, one has $\limsup w_{n+1}w_{n+2}\ge g^2/24$.
* If the adjacent products tend to zero, the geometric mean of $c_n$ must tend to zero even on every interval $[N,\lfloor(1+\epsilon)N\rfloor]$ for fixed $\epsilon>0$. On each such interval there must be a length at which new competing cuts consume nearly all of the candidate count, up to $o(T_n)$.

## 1. Which first extensions survive?

Fix $x\in U_n$. At either end try both bits, giving four marked attempts. The cut separating the new letter is legal. Each other cut comes from a cut of $x$ by extending its outside child on the chosen end. At the unique old legal cut $x=pq$, the right attempt with bit $a$ is blocked by that cut precisely if $qa$ is Ulam and $p\ne qa$. Use the reversed rule on the left. Reversal preserves membership by induction and preserves the count of legal cuts.

Let $K_n$ count attempts, over all $x$, for which this old legal cut no longer blocks. Of those, let $F_n$ count attempts having a rival from **any previously illegal cut**. Count the attempt once even if there are several rivals. Previously illegal includes a cut of equal halves that becomes legal. Then

$$
S_{n+1}=K_n-F_n. \tag{1}
$$

Indeed the survivors have exactly the indicated one-bit cut, and a successful word uniquely recovers the old word, end and bit.

A lower bound uses $L_n$, the count of $U_n$ words whose unique cut has shorter side at most 9. For each $1\le j\le9$, no $v\in U_j$ has both $v0$ and $v1$ Ulam. This finite fact is verified directly by [check.js](check.js), and at $j=10$ there are two exceptions. Therefore extending on the short child's end leaves at least one attempt unblocked by the old cut. Ties may use either end. Hence

$$
K_n\ge L_n. \tag{2}
$$

## 2. The second extension

Let $l_x,r_x$ be the counts of successful left and right attempts on $x$. For a successful first step $v=xa$, the possible next steps are as follows. Reverse for a left first step.

* **Same end.** Only $xaa$ can work. Appending the other bit makes the cut $x\mid a(1-a)$ legal, competing with the new one-bit cut. Repeating the bit makes the two-letter child non-Ulam.
* **Other end.** For $bxa$ one must have $bx\notin U_{n+1}$. Otherwise $bx\mid a$ competes with $b\mid xa$. When $bx$ fails, the latter cut is the only legal endpoint cut.

In both cases these rules exclude exactly the obstruction obtained from the unique cut of $v$. There is one repeat proposal per success and

$$
X_n=\sum_{x\in U_n}\big(r_x(2-l_x)+l_x(2-r_x)\big)
    =2 S_{n+1}-2\sum_{x\in U_n}l_x r_x
$$

switch proposals. Thus $0\le X_n\le 2 S_{n+1}$. Count proposals with their histories until success has been checked.

Let $G_n$ count remaining proposals blocked by one or more other legal cuts, once per proposed history. All these cuts project to previously illegal cuts of $v$. In checking $xaa$ one must include the opposite endpoint as well as all internal cuts. This is essential even when no internal cut is legal, as Section 4 shows.

Every successful output has a unique history of two cuts. Conversely a surviving proposal gives exactly this history. Consequently

$$
\boxed{C_n=K_n+X_n-F_n-G_n},\qquad
L_n+X_n-F_n-G_n\le C_n\le \min(3S_{n+1},S_{n+2}). \tag{3}
$$

The count uses only data through length $n$. At step one all proper factors have length at most $n$. At step two internal cuts again have both factors of length at most $n$. The opposite endpoint of a repeat can require a length-$n+1$ test, which is evaluated by counting cuts using the same shorter sets. No length-$n+2$ membership table is needed.

## 3. Passing to full-language proportions

Let $p_n=w_{n+1}w_{n+2}$ and $B_n=T_n^2 T_{n+1}$. All $T_n$ are positive, for instance from the words consisting of a 1 followed by zeros. By (3),

$$
p_n\ge \frac{C_n^2}{3 T_{n+1}T_{n+2}}
      =\frac{c_n^2}{3}\frac{B_n}{B_{n+1}}. \tag{4}
$$

This avoids any bounded-ratio assumption on the growth of the language. For $4\le a\le b$ and $d=b-a+1$ the unknown intermediate factors telescope, giving

$$
\left(\prod_{n=a}^b c_n\right)^{2/d}
\le 3\left(\prod_{n=a}^b p_n\right)^{1/d}
       \left(\frac{B_{b+1}}{B_a}\right)^{1/d}
\le 3\left(\prod_{n=a}^b p_n\right)^{1/d} 2^{(3b+4)/d}. \tag{5}
$$

The last step uses only $T_j\le2^j$ and $B_a\ge1$. For $a=4$ the last power of two tends to 8. The upper limit of the geometric means of $p_n$ cannot exceed $\limsup p_n$ by bounding the tail by any larger constant. This proves the lower bound $g^2/24$ in the introduction.

If $p_n\to0$, take $a=N$, $b=\lfloor(1+\epsilon)N\rfloor$ for fixed $\epsilon>0$. The power of two stays bounded and the geometric mean of the products $p_n$ tends to zero. Thus the minimum of $c_n$ on this interval tends to zero. At a minimizing length $n=n(N)$, (2) and (3) imply

$$
F_n+G_n=K_n+X_n-o(T_n)\ \ge\ L_n+X_n-o(T_n). \tag{6}
$$

This is a necessary condition involving the two generations of newly legal competing cuts. In particular a uniform eventual lower bound $(L_n+X_n-F_n-G_n)/T_n\ge\gamma>0$ would give $\limsup p_n\ge\gamma^2/24$.

The gap is a lower bound on the surviving counts, or on their geometric means. A small $C_n$ alone cannot show $p_n$ is small, because one-bit successes at length $n+2$ can also come from parents with an internal cut. No frequency assumption about short children or about the newly legal cuts is used.

## 4. A repeat can fail solely at the opposite endpoint

For every integer $k\ge0$, the word $0001^{4k+3}$ has exactly the two endpoint cuts. Both come from possible repeat histories and neither yields a successful word.

To see this, let $f_i(j)$ be membership of $0^i1^j$ for $i,j\ge1$. The only possible legal cuts peel a letter off an end, since any internal cut leaves a constant factor of length at least two. For $i,j\ge2$ the two tests are $f_{i-1}(j)$ and $f_i(j-1)$, so membership is their exclusive OR. The boundary values $f_1(j)=f_i(1)=1$ follow by induction from 01. Consequently $f_2(j)$ holds exactly for odd $j$, and $f_3(j)$ holds exactly for $j\equiv1,2\bmod4$.

At $j=4k+3$ the two cut tests $f_2(j)$ and $f_3(j-1)$ are true. Removing two letters at the left gives $f_1(j)=1$ and removing two at the right gives $f_3(j-2)=1$. Thus both endpoint parents themselves arose by repeating on the indicated side. An internal-cut-only test would count two spurious histories. This family is a counterexample to that test, with no claim of positive weight. Even its count of two histories at the indicated lengths divided by $T_n$ vanishes by the [known growth bound](../growth).

## Replay

Run the plain JavaScript checker from the repository root, for example with Node.js 18 or later.

    node mod3-one-bit-transitions/check.js

It uses exact integers, checks the short-child fact and the endpoint counterexample at small lengths, and compares the predicted output set from data through $n$ with a complete independent scan through $n+2$ for $4\le n\le14$. It also verifies the telescoping products by integer arithmetic. The all-length assertions rely on the counting proof above.
