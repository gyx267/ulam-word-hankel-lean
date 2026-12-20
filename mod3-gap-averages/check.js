"use strict";

// Plain JavaScript. Run node mod3-gap-averages/check.js.
function check(ok, label) {
    if (!ok) throw new Error(label);
}

function bits(w) {
    let r = 0;
    for (const b of w) r = (2*r + Number(b)) % 3;
    return (r+w.length%2)%3 === 0 ? 2 : -1;  // 2h(w)
}

const cache = new Map();
function ulam(w) {
    return w.length === 1 || legal(w).length === 1;
}
function legal(w) {
    if (cache.has(w)) return cache.get(w);
    const cuts = [];
    for (let j = 1; j < w.length; ++j) {
        const x = w.slice(0,j), y = w.slice(j);
        if (x !== y && ulam(x) && ulam(y)) cuts.push(j);
    }
    cache.set(w,cuts);
    return cuts;
}

// Recompute the complete local polynomial from first-mark counts.
function error(A,D) {
    let ans = -Number(A.length === 1);
    for (let i = 0; i < A.length; ++i) {
        let t = 0;
        for (let j = i+1; j < A.length && A[j]-A[i] <= D; ++j) ++t;
        ans += t === 0 ? 1 : t === 1 ? -1 : 0;
    }
    return ans;
}

function gapSum(A,lo,hi) {  // lo <= D < hi
    const count = x => Math.max(0,Math.min(hi,x)-lo);
    let ans = 0;
    for (let i = 1; i < A.length; ++i) {
        ans += 2*count(A[i]-A[i-1]);
        if (i>1) ans -= count(A[i]-A[i-2]);
    }
    return ans;
}

const first = A => A.length >= 2 ? A[1]-A[0] : 0;
let intervals = 0;
for (let mask = 0; mask < 512; ++mask) {
    const A = Array.from({length: 9}, (_,i) => i+1).filter(i => mask & (1<<(i-1)));
    const partial = [0];
    for (let D = 0; D < 12; ++D) partial.push(partial[D]+error(A,D));
    for (let lo = 0; lo < 12; ++lo) for (let hi = lo+1; hi <= 12; ++hi) {
        check(partial[hi]-partial[lo] === gapSum(A,lo,hi), "interval");
        ++intervals;
    }
    const last = A.length >= 2 ? A[A.length-1]-A[A.length-2] : 0;
    check(partial[8] === first(A)+last, "end gaps");
    for (let q = 1; q <= 6; ++q)
        check(Math.abs(partial[2*q]-partial[q]) <= 8, "uniform bound");
}
console.log("Cut-set intervals checked", intervals);

const layers = [[], ["0","1"]];
for (let n = 2; n <= 12; ++n) {
    const layer = [];
    let direct = 0, full = 0, Y = 0, M = 0, bias = 0;
    for (let i = 0; i < 2**n; ++i) {
        const w = i.toString(2).padStart(n,"0"), h = bits(w), A = legal(w);
        if (A.length === 1) { layer.push(w); bias += h; }
        for (let D = 0; D <= n-3; ++D) {
            full += h * error(A,D);
            if (D) direct += h * error(A,D);
        }
        Y += h * first(A);
        M += h * A.length;
    }
    layers.push(layer);
    if (n < 4) continue;
    let product = 0;
    const score = v => v.reduce((s,w) => s+bits(w),0);
    for (let i = 1; i < n; ++i)
        product += score(layers[i])*score(layers[n-i])/2;
    if (n%2 === 0) for (const v of layers[n/2]) product -= bits(v+v);
    check(M === product && full === 2*Y, "signed end-gap sum");
    check(direct === 2*Y-M+bias, "positive cutoffs");
    check(Math.abs(direct-(2*Y-M)) <= 2*layer.length, "normalized estimate");
}
console.log("Full-language signed identities checked at n=4..12");

let examples = 0;
for (const q of [2,4,8,16]) for (const k of [3,4,5]) {
    cache.clear();
    const n = (k+1)*q, scores = Array(q).fill(0);
    let dyadicMax = 0;
    for (let s = 0; s < q; ++s) for (let t = 0; t < q; ++t) {
        const a = q-1-s, b = (k-1)*q+s+t, c = q-1-t;
        const w = "0".repeat(a)+"1"+"0".repeat(b)+"1"+"0".repeat(c);
        const A = legal(w);
        check(w.length === n && A.length >= k, "length and grid");
        check(bits(w) === ((s+t)%2 ? -1 : 2), "character");
        for (let i = 1; i <= k; ++i) check(A.includes(i*q), "base grid");
        if (s+t < q) check(A.length === k, "single grid");
        else {
            check(A.some(d => d < q), "extra grid");
            for (let i = 2; i < A.length; ++i)
                check(A[i]-A[i-2] <= q, "two gaps");
        }
        let subtotal = 0;
        for (let D = q; D < 2*q; ++D) {
            const g = error(A,D);
            check(g === (s+t<q ? 2-k : 0), "constant error");
            scores[D-q] += bits(w)*g;
            subtotal += bits(w)*g;
        }
        dyadicMax = Math.max(dyadicMax,Math.abs(subtotal));
        ++examples;
    }
    check(scores.every(s => 4*s === (2-k)*q*(q-2)), "signed class sum");
    check(dyadicMax === 2*q*(k-2), "wordwise witness");
}
console.log("Two-one words checked by literal recursion", examples);
