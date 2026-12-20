# Exact two-bit packing for lengths 20 through 23

AI generated the search, certificates, verification code and write-up. These are finite computer-verified optima. They have no Lean formalization. The asymptotic equidistribution question remains open here.

From the repository root run `sh mod3-packing-comparison/check.sh` on Linux with g++ (C++17) and GNU coreutils. The script verifies the three new lengths and reuses both original [length-23 certificates](../mod3-packing-n23). It prints a PASS line only when the constructive and exhaustive bounds agree.

Keep leading zeros. Both letters are Ulam. A longer word is Ulam exactly when it admits a unique cut into two distinct Ulam words. A triple has one word from each binary-value residue modulo 3. Its words agree outside two positions, chosen separately for each triple. No word can be used twice.

## Separating the losses

Let T count all Ulam words of this length. Let m be the smallest residue count, E the smallest count of *eligible* words in a residue class (those in at least one allowed triple), and M the maximum number of disjoint triples. Then M ≤ E ≤ m and

```text
T − 3M = (T − 3m) + 3(m − E) + 3(E − M).
```

The first term is the exact loss for arbitrary balanced triples, since one can take any m words per class without a locality constraint. The second measures the loss in the counting bound from ineligibility. The last measures the extra cost of simultaneous disjointness.

| n | T | m | E | M | E − M | (E − M)/E | 3M/T |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 225166 | 56370 | 55550 | 55416 | 134 | 0.2412% | 73.8335% |
| 21 | 441724 | 114476 | 112996 | 112672 | 324 | 0.2867% | 76.5220% |
| 22 | 876238 | 231722 | 229294 | 228850 | 444 | 0.1936% | 78.3520% |
| 23 | 1717748 | 464428 | 459464 | 458708 | 756 | 0.1645% | 80.1121% |

| n | Residue imbalance (words) | Eligibility loss | Conflicts | Total uncovered |
| ---: | ---: | ---: | ---: | ---: |
| 20 | 56056 | 2460 | 402 | 58918 |
| 21 | 98296 | 4440 | 972 | 103708 |
| 22 | 181072 | 7284 | 1332 | 189688 |
| 23 | 324464 | 14892 | 2268 | 341624 |

Relative conflict loss increases from 20 to 21, then decreases twice. Even a proof that (E − M)/E tends to zero would leave the first term uncontrolled. Equidistribution is equivalent to (T − 3m)/T tending to zero, since each class size is between m and T − 2m.

## Checking the bounds

The C++ verifier enumerates ordered concatenations by length and independently generates every valid triple on each two-bit face through a root. A root has residue r = 0 for these even lengths and r = 2 for the odd lengths. The verifier checks that the chosen class minimizes the eligible counts.

* **Lower bound.** Decode `matching.b64` as one byte per Ulam root, in increasing integer order, including ineligible roots. A zero skips it. A positive byte selects the one-based rank in the lexicographically sorted list of partner pairs. The two partners have residues r+1 and r+2 modulo 3, in that order. After decoding, check Ulam membership, residues, the two varying bit positions and global disjointness.
* **Upper bound.** For the roots in `obstruction.txt`, retain **all** options. Connect two roots when any of their options can share a partner. In each component, maximize the number used by branching on skipping each root or assigning any unused pair. The only pruning bound counts all remaining roots as usable. If a subset of k eligible roots has maximum h, at least k − h of the E roots are lost in any global packing. Summing over components gives exactly the deficits above.

| n | Selected roots | Options | Components | Largest component | Sum of maxima |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 460 | 1476 | 170 | 8 | 326 |
| 21 | 896 | 2480 | 304 | 9 | 572 |
| 22 | 1140 | 3480 | 416 | 11 | 696 |
| 23 | 2220 | 7012 | 864 | 11 | 1464 |

The certificates suffice to verify optimality without rerunning the heuristic that found them. Starting from the chain and branching repairs described for length 23, reoptimizing small components closed four remaining one-triple gaps at length 21. At length 22 the final repair also reassigned two outside triples.

## 中文摘要

20 到 23 位的最优配平分别为 **55,416、112,672、228,850、458,708 组**。从仓库根目录运行 `sh mod3-packing-comparison/check.sh` 可逐项核验。未覆盖词数分为三项，分别来自余数人数失衡、局部资格限制和搭档冲突。即使最后一项占比趋零，仍需控制第一项才能证明渐近等分布。以上为 AI 完成的有限计算，未经 Lean 形式化。
