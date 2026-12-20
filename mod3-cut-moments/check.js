"use strict";

// Standalone exact checks. Run node mod3-cut-moments/check.js.
function check(ok, label) {
    if (!ok) throw new Error(label);
}

function choose(n, k) {
    if (k < 0 || k > n) return 0;
    let v = 1;
    for (let j = 1; j <= k; ++j) v = v*(n-j+1)/j;
    return v;
}

function subset(A, mask) {
    return A.filter((_, i) => mask & (1 << i));
}

// Direct enumeration of nonempty marked subsets, independent of the formulas.
function moments(A, D) {
    const M = Array(A.length+1).fill(0);
    for (let mask = 1; mask < (1 << A.length); ++mask) {
        const B = subset(A, mask);
        if (B[B.length-1]-B[0] <= D) ++M[B.length];
    }
    return M;
}

function polynomial(M, L) {
    let P = 0;
    for (let j = 1; j < M.length && j <= L; ++j)
        P += (j%2 ? 1 : -1)*j*M[j];
    return P;
}

// Compute the signed gap correction and its nonnegative local majorant.
function gaps(A, D) {
    if (A.length < 2) return [0, 0];
    const g = A.slice(1).map((x, i) => x-A[i]);
    let positive = Number(g[0]>D) + Number(g[g.length-1]>D), negative = 0;
    for (let j = 1; j < g.length; ++j) {
        const a = g[j-1], b = g[j];
        if (a>D && b>D) ++positive;
        if (a<=D && b<=D && a+b>D) ++negative;
    }
    return [positive-negative, positive+negative];
}

function tail(A, D, L) {
    let H = 0;
    for (const i of A) {
        const t = A.filter(j => j>i && j-i<=D).length;
        if (t >= L) H += choose(t-1,L-1) + t*choose(t-2,L-2);
    }
    return H;
}

function kernel(t, L) {
    let v = 0;
    for (let j = 0; j <= Math.min(t,L-2); ++j)
        v += (j%2 ? 1 : -1)*(j+2)*choose(t,j);
    return v;
}

const universe = Array.from({length: 9}, (_, i) => i+1);
let trials = 0, jumps = 0;
for (let mask = 0; mask < 512; ++mask) {
    const A = subset(universe, mask);
    for (let D = 1; D <= 9; ++D) {
        const M = moments(A, D);
        const [G,J] = gaps(A, D);
        const full = polynomial(M, 10);
        check(full === Number(A.length===1)+G, "gap identity");
        check(J*(D+1) <= 2*8, "gap majorant");
        for (let L = 2; L <= 10; ++L) {
            const H = tail(A, D, L);
            const P = polynomial(M, L);
            check(P === full+(L%2 ? H : -H), "local tail identity");
            check(H <= (L+1)*(M[L+1] || 0), "first omitted moment");
            check(H >= (L+1)*(A.length-L*Math.ceil(9/(D+1))), "block lower bound");
            let pairs = A.length;
            for (let i = 0; i < A.length; ++i)
                for (let j = i+1; j < A.length && A[j]-A[i] <= D; ++j)
                    pairs += kernel(j-i-1, L);
            check(P === pairs, "outer pair identity");
            if (D >= 8 && A.length>L)
                check(H === A.length*choose(A.length-2,L-1), "ordinary tail");
            ++trials;
        }
        for (const p of A) {
            const old = polynomial(moments(A.filter(i => i!==p), D), 10);
            check(Math.abs(full-old)<=3, "single-cut change");
            ++jumps;
        }
    }
}
console.log("Cut-set checks", trials, "single-cut deletions", jumps);

const words = [[]], U = new Set(["0","1"]), layers = [[]];
const charge = w => (parseInt(w,2)+w.length%2)%3;
const h2 = w => charge(w) === 0 ? 2 : -1;
const sign = r => r%2 ? -1 : 1;
function cuts(w, raw) {
    const C = [];
    for (let i = 1; i < w.length; ++i) {
        const x = w.slice(0,i), z = w.slice(i);
        if ((raw || x!==z) && U.has(x) && U.has(z)) C.push(i);
    }
    return C;
}

function table(n) {
    const a = Array.from({length: 2**n}, (_,v) => v.toString(2).padStart(n,"0"));
    words.push(a);
    const layer = n===1 ? a : a.filter(w => cuts(w,false).length===1);
    layers.push(layer);
    for (const w of layer) U.add(w);
}

// Return counts by residue of each mask class. Test the two extreme cuts first.
function groups(length, y, left) {
    const classes = new Map();
    for (const x of layers[length]) {
        if (!U.has(left ? x+y : y+x)) continue;
        let mask = 0;
        for (let s = 1; s < y.length; ++s)
            if (U.has(left ? x+y.slice(0,s) : y.slice(s)+x))
                mask |= 1 << (s-1);
        const v = classes.get(mask) || [0,0,0];
        ++v[charge(x)];
        classes.set(mask, v);
    }
    return classes;
}

const norm2 = v => v[0]**2+v[1]**2+v[2]**2-v[0]*v[1]-v[0]*v[2]-v[1]*v[2];
const size = v => v[0]+v[1]+v[2];
const pop = m => m.toString(2).split("1").length-1;

function geometry(n, D, L) {
    let first = 0, pairs = 0, energyL = 0n, energyR = 0n;
    for (let a = 1; a < n; ++a)
        first += layers[a].reduce((s,x) => s+h2(x),0)
            * layers[n-a].reduce((s,z) => s+h2(z),0)/2;
    // Common denominator for the energies at these small lengths.
    const scale = 128n;
    let denominator = 1n;
    for (let k = 1n; k <= scale; ++k) denominator *= k;
    for (let d = 1; d <= D; ++d) {
        for (let a = 1; a+d < n; ++a) {
            const c = n-a-d;
            for (const y of words[d]) {
                const X = groups(a,y,true), Z = groups(c,y,false);
                for (const [A,u] of X) for (const [B,v] of Z) {
                    const mult = kernel(pop(A&B),L);
                    if (!mult) continue;
                    let value = 0;
                    for (let i = 0; i < 3; ++i) for (let j = 0; j < 3; ++j) {
                        const e = sign(d+c)*i+sign(c)*charge(y)+j;
                        value += u[i]*v[j]*(e%3 === 0 ? 2 : -1);
                    }
                    check(value**2 <= 4*norm2(u)*norm2(v), "character bound");
                    pairs += value*mult;
                    const s = BigInt(size(u)), t = BigInt(size(v));
                    check(s<=scale && t<=scale, "energy denominator");
                    energyL += BigInt(Math.abs(mult)*norm2(u))*t*(denominator/s);
                    energyR += BigInt(Math.abs(mult)*norm2(v))*s*(denominator/t);
                }
            }
        }
    }
    check(energyL === energyR && BigInt(Math.abs(pairs))*denominator <= 2n*energyL,
          "reversal and energy");
    return first+pairs;
}

let tests = 0;
for (let n = 1; n <= 11; ++n) {
    table(n);
    if (n < 3) continue;
    for (const D of new Set([1, Math.min(3,n-2), n-2])) {
        for (const L of new Set([2,3,D+1])) {
            let raw = 0, legal = 0, square = 0, signedG = 0, signedH = 0;
            let count = 0;
            for (const w of words[n]) {
                const A = cuts(w,false), B = cuts(w,true);
                const p = polynomial(moments(A,D),L), q = polynomial(moments(B,D),L);
                count += A.length;
                legal += h2(w)*p;
                raw += h2(w)*q;
                signedG += h2(w)*gaps(A,D)[0];
                signedH += h2(w)*tail(A,D,L);
            }
            if (n%2 === 0) for (const v of layers[n/2]) {
                const A = cuts(v+v,true);
                square += h2(v+v)*(polynomial(moments(A,D),L)
                    - polynomial(moments(A.filter(i => i!==n/2),D),L));
            }
            let expected = n%2 ? 0 : -layers[n/2].length;
            for (let i = 1; i < n; ++i) expected += layers[i].length*layers[n-i].length;
            check(count === expected, "first unsigned moment");
            check(raw === geometry(n,D,L) && raw-square === legal, "mask and square");
            check(legal-signedG+(L%2 ? -signedH : signedH)
                  === layers[n].reduce((s,x) => s+h2(x), 0), "signed total");
            ++tests;
        }
    }
}
console.log("Signed Ulam geometry checks", tests, "through length 11");
