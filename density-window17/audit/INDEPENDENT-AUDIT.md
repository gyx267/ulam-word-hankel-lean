# Independent audit of the full-language seventeen-length Ulam density bound

Result: mathematical statement and formal proof pass. Source archive SHA256 8c6f924ec7eb6a94765d14f0280d81349ce646fbe50199dc71ef8053801baa31. Its replay.sh has a purely operational version-gate error. Use the corrected Window17-Unconditional-Lean419-r2.zip, SHA256 afb3cca5b333ae230b5a235c37f2db3d967dd1e11caf404c942b71bc9ba016a8. Zip-to-zip comparison finds precisely two changed members: the launcher and its SHA256 manifest. All 84 Lean source files, all encoded data, and the module order are byte-identical.

## Statement and quantifiers

U of a singleton binary word is true, U of the empty word is false, and all longer words are true exactly when **one position** splits the word into two distinct nonempty true words. Ordered positions are tested once each, not modulo reorderings, complement, reversal or translation. Define A(n) by counting every length-n bit string; starting zeroes are significant. For each integer m>=17,
  sum(i=0..16) 2^(16-i) A(m+i) <= 556916 * 2^m.
Equivalently, the average of d(m+i)=A(m+i)/2^(m+i) is at most 139229/278528, less than one half by exactly 35/278528. This implies limsup as L tends to infinity of sup_m [sum(i=0..L-1)d(m+i)/L] <= 139229/278528. It does not imply the same upper bound at every single length, decay to zero, an exponential upper growth rate less than 2, or equidistribution of residues.

## Independent mathematical checks

Take all short strings x of length 16 and tails p of length m. Mark i=0,...,16 when x[i:]p is true. Put i→j when i<j and the short block x[i:j] is true. Every marked vertex can have at most one marked outgoing neighbour. Indeed each such neighbour j realizes a distinct admissible split of x[i:]p. Its short part has length at most 16, strictly smaller than the right part of length at least m>=17; equal-child exclusion cannot invalidate this argument. The capacity c(x) is the maximum number of marks satisfying that necessary condition, not an assumption that every eligible mask occurs as a real suffix pattern. Summing over x,p gives the bound: for a fixed i the first i letters are free; thus a true word of length m+16-i contributes with multiplicity 2^i. Denominator clearing gives exactly the displayed integer expression.

For arbitrary starts and L>=17, write L=17+17k+r, 0<=r<17. The first 17 and final r positions cost at most 17+r; each intervening complete block has the proven bound. Taking h=m+L-1 in arbitrary_long_window gives the stated real-density consequence with error at most (17+r)(1-c)/L for c=139229/278528, uniformly in the starting index. This asymptotic corollary is a mathematical interpretation of the integer Lean theorem; no separate Lean limit theorem is claimed.

## Kernel replay

All 90 manifest entries pass. Source inventory matches the entire 84-module dependency order; only bundled Std/Init is external. No project oleans were present in the new temporary directory. The first script really exited 1 because it expected a space instead of the comma in the official version string. The independent run checked the full version triple/commit string directly, then carried out its unmodified compiler loop with LEAN_PATH=. and flags -j1 -DElab.async=false -DwarningAsError=true, using the unmodified source. Compiled all 84 modules between 03:54:20 and 04:01:18 UTC. Final #print axioms for uniform_seventeen and arbitrary_long_window give precisely propext, Classical.choice and Quot.sound. No sorry, admit, custom axiom, unsafe, native_decide, compiler-trust override or executable override found in sources. Replay and original preflight rejection logs included.

## Independent exhaustive numerical algorithm

Unlike the producer's descending vertex branch-and-bound, independent17.cpp splits all seventeen ordered vertices into the bottom nine and top eight. It starts its own literal word recurrence for every binary word of length <=16, tracking child lengths and comparing contents separately.

For a chosen bottom set L, discard it if any selected vertex already has two outgoing bottom neighbours. For each bottom vertex i record allowance 2 (unselected, so unrestricted), 1 (selected with zero outgoing bottom neighbours), or 0 (selected with one). For the fixed 8-bit bottom arc graph, store the largest |L| at the exact nine-trit vector, then take the upper-orthant maximum along each digit. For each possible internally valid top set H, compute the number of outgoing edges from each bottom vertex to H, clipped at 2. Look up the upper-orthant table at that vector: it is exactly max feasible |L| under H, because no top vertex has an outgoing edge to a bottom vertex. Maximize |H|+|L| over H. Compare the result to the producer's threshold masks lane by lane, not merely their sum.

65536/65536 exact matches; sum=556916; local maxima histogram:
7:1472, 8:35678, 9:24062, 10:3400, 11:624, 12:198, 13:62, 14:24, 15:10, 16:4, 17:2.

For numerical replay, place both independent17.cpp and unpack_caps.py at the root of the extracted corrected archive; run:
  python3 unpack_caps.py
  c++ -O2 -std=c++20 independent17.cpp -o independent17
  ./independent17 caps.bin
This numerical test is additional evidence, not trusted by the Lean kernel. AI-generated audit. No upstream repository changes or claims of first discovery.
