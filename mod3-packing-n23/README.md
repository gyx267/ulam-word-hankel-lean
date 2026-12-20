# Exact two-bit packing for binary Ulam words of length 23

**458,708 disjoint triples cover 1,376,124 of 1,717,748 words (80.11210026%).** This is the maximum for the rule below. AI carried out the search and wrote the code, certificates and explanation. This is a finite, computer-checked result. It has no Lean formalization and gives no asymptotic equidistribution theorem.

## Reproduce

Run these commands from the repository root on Linux. The first command enters the directory containing this README.

```sh
cd mod3-packing-n23
sh check.sh
```

This requires a C++17 compiler (`g++`), Python 3 and standard Unix utilities. No solver or network access is needed. The script prints its temporary output directory. It checks the hashes, runs both verifiers, reconstructs the greedy baseline and final packing from scratch, compares the data byte for byte, checks the example below and tests rejection of duplicate words and duplicate obstruction roots.

For a smaller check using only the Python standard library, run `python3 audit.py` in this directory. The expected last line is

```text
PASS optimum 458708 triples, 1376124/1717748 = 80.11210026%
```

To export all triples and run the C++ verifier separately, choose a new output filename.

```sh
python3 audit.py matching.txt
g++ -std=c++17 -O3 verify.cpp -o verify
./verify matching.txt obstruction.txt
```

## Rule and lower bound

Keep leading zeros. Both one-letter words are Ulam. For a longer word, exactly one cut must give two distinct Ulam words. Two words of different lengths are distinct even if their integer values agree.

A triple consists of three length-23 Ulam words with binary values equal to 0, 1 and 2 modulo 3, respectively. They agree outside a pair of bit positions. Each triple may choose its own pair. No word can appear twice. The least significant bit is numbered 0.

| Construction | Triples | Words covered |
| --- | ---: | ---: |
| Deterministic greedy scan | 386,493 | 1,159,479 |
| Single-blocker chains | 455,291 | 1,365,873 |
| Branching repairs | 458,708 | 1,376,124 |

For example, removing `(273, 274, 275)` from the greedy packing permits both `(258, 259, 275)` and `(273, 131857, 785)`. The new pairs of varying positions are {0,4} and {9,17}. Both triples fit alongside the retained greedy triples.

To enumerate candidates, complement odd-numbered bits as a change of coordinates. Since 2^i is congruent to (−1)^i modulo 3, the original residue equals the new Hamming weight minus the number of odd positions, modulo 3. Relative weights in a square are 0, 1, 1, 2. A valid triple therefore follows two upward edges from the bottom through either middle corner to the top. All membership tests use the original words.

Each triple contains a unique residue-2 word, called its root. Starting from the greedy scan, `reproduce.cpp` tries unmatched roots in order of increasing number of options. Inserting a pair of partners displaces up to two existing triples. The search locks new assignments and recursively reassigns the displaced roots, undoing failures. A success adds one triple. Depth and node limits bound the search. Optimality follows from the upper certificates.

## Upper bound by counting

There are 626,660, 626,660 and 464,428 words in the three residue classes. The file `counts.txt` gives three labelled sets.

* **Z** contains 4,964 roots with no option.
* **R** contains 1,728 roots. Every legal pair for each of them intersects **S**, a set of 976 partners. Disjointness leaves at least 752 roots of R unused.
* Four additional blocks each lose at least one root. Their 16 roots are disjoint from one another and from Z and R. The blocks are listed in `audit.py`, which recomputes all their options.

One block has roots 5954105, 1612337, 1219124, 1219121 in that order. The first requires 1743417. Given this choice, the second needs 1743408 and 1743409. Every option of the third uses 1743408 or 1219120, and every option of the fourth uses 1743409 or 1219120. Thus the last two would both require 1219120. Reversal, complementation and their composition yield the other blocks. The checker verifies each directly.

This gives **464,428 − 4,964 − (1,728 − 976) − 4 = 458,708** triples at most.

## Upper bound by exhaustive local search

The independent C++ checker generates Ulam words by ordered concatenation. It tries all pairs of varying positions through each root and all pairs of other corners. It finds 8,096,892 triples, with eligible residue counts (606,978, 606,978, 459,464).

The 2,220 roots in `obstruction.txt` have 7,012 options in total. Connect two roots when their options can share a partner. The resulting 864 components have at most 11 roots each. Branch on skipping each root or assigning a pair of unused partners. Prune only if covering every remaining root cannot improve the current best. The sum of component maxima is 1,464. Thus any global packing has size at most **459,464 − (2,220 − 1,464) = 458,708**.

To discover the subset, start with the 176,420 roots that have 1 to 12 options. Ignore partners private to one remaining root. Remove a root with an option requiring no shared partner, and discard options whose shared partners strictly contain those of another option of that root. Repeat to stability. The threshold was chosen empirically. The verifier restores every original option before computing the bound. It also searches subsets of shared partners to produce R and S for the counting check.

## Certificate format

`matching.b64` is Base64 of one byte per residue-2 Ulam word in increasing integer order. Zero skips the root. A positive byte is a one-based rank in the lexicographically sorted list of legal (residue-0, residue-1) pairs for that root. The expanded text has 458,708 rows of three decimal integers in residue order with LF endings. Its SHA-256 is `944680e408c99e36776e648ddd13f06797f6561699c419392ccf14b0102a8a17`. The three log files contain expected output. Source reconstruction and the two upper-bound checks use integer operations throughout.

## 中文摘要

长度 23 的二进制 Ulam 词中，每组三词的模 3 余数各不相同，且只在任选的两个位置上允许有差异。各组可以选不同位置，不能重复用词。最优为 **458,708 组，覆盖 80.11210026%**。比原贪心多 216,645 个词。459,464 个有资格的余数 2 词中，搭档冲突迫使至少 756 个落单，构造正好达到上界。在本目录运行 `python3 audit.py` 可独立复核，运行 `sh check.sh` 可完整重建。本研究、代码和说明由 AI 完成，仅为该长度的有限计算结果，未经 Lean 形式化，不能推出渐近等分布。
