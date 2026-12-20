"use strict";

// Exact finite cross-checks for the interior-grouping theorem.
// No dependencies. Use node mod3-one-bit-interiors/check.js.

function check(ok, message) {
    if (!ok) throw new Error(message);
}

function h2(w) {
    const r = (parseInt(w, 2) + w.length % 2) % 3;
    return r === 0 ? 2 : -1;
}

function reverse(w) {
    return [...w].reverse().join("");
}

function words(n) {
    return Array.from({length: 2 ** n}, (_, i) => i.toString(2).padStart(n, "0"));
}

// The projection inequality also holds for arbitrary reversal-closed sets.
function projection(V) {
    const count = new Map();
    let q = 0;
    for (const v of V) {
        check(V.has(reverse(v)), "reversal");
        if (h2(v) === 2) continue;
        ++q;
        const z = v.slice(1);
        count.set(z, (count.get(z) || 0) + 1);
    }
    let ones = 0, twos = 0;
    for (const [z, k] of count) {
        if (k === 1) {
            ++ones;
        } else {
            check(k === 2 && h2(z) === 2, "doubleton");
            ++twos;
            const x = ["0", "1"].map(a => a + z.slice(0, -1))
                .filter(prefix => h2(prefix) === -1);
            check(x.length === 1 && count.get(reverse(x[0])) === 1, "charge");
        }
    }
    check(twos <= ones && q === ones + 2*twos, "projection bound");
    return {q, ones};
}

const orbitReps = words(4).filter(w => w <= reverse(w));
for (let s = 0; s < 2 ** orbitReps.length; ++s) {
    const V = new Set();
    orbitReps.forEach((w, i) => {
        if (s & (1 << i)) V.add(w).add(reverse(w));
    });
    projection(V);
}
console.log("Reversal-closed sets checked at length 4:", 2 ** orbitReps.length);

const U = new Set(["0", "1"]);
let V = new Set(U);
let prev = null;
for (let n = 2; n <= 15; ++n) {
    const next = new Set();
    let directCount = 0, directScore = 0;
    for (const w of words(n)) {
        const cuts = [];
        for (let i = 1; i < n; ++i) {
            const x = w.slice(0, i), y = w.slice(i);
            if (x !== y && U.has(x) && U.has(y)) cuts.push(i);
        }
        if (cuts.length !== 1) continue;
        next.add(w);
        if (cuts[0] === 1 || cuts[0] === n-1) {
            ++directCount;
            directScore += h2(w);
        }
    }
    for (const w of next) U.add(w);
    if (n === 2) { V = next; continue; }

    const {q, ones} = projection(V);
    const L = 2*V.size;
    let M = 0, p = 0, oldScore = 0;
    for (const v of V) {
        const d = Number(next.has(v+"0")) + Number(next.has(v+"1"));
        M += d;
        p += Number(d !== 1);
        oldScore += h2(v);
        if (n >= 5 && U.has(v.slice(0, -1))) {
            const opposite = v.endsWith("1") ? "0" : "1";
            check(!next.has(v + opposite), "second cut of right length 2");
        }
    }
    check(directCount === 2*M, "orientations");
    const gap = Math.min(M, L-M);
    const groups = new Map();
    let B = 0;
    for (const v of V) {
        const z = v.slice(1);
        let value = 0, K = 0, d = 0, t = 0;
        for (const a of ["0", "1"]) {
            const ok = Number(next.has(v+a)), score = h2(v+a);
            K += score;
            d += ok;
            value += (L*ok-M)*score;
            if (ok && h2(v) === -1) t += score === 2 ? 1 : -1;
        }
        check(2*value === -(L*d-2*M)*h2(v) + 3*L*t, "two terms");
        B += Math.abs(value);
        const g = groups.get(z) || {value: 0, K: 0, noncentral: 0};
        g.value += value;
        g.K += K;
        g.noncentral += Number(h2(v) === -1);
        groups.set(z, g);
    }
    let A = 0, E = 0;
    for (const g of groups.values()) {
        check(Math.abs(g.K) === (g.noncentral === 1 ? 1 : 2), "integer coefficient");
        if (g.noncentral === 1) check(Math.abs(g.value) >= gap, "one noncentral");
        A += Math.abs(g.value);
        E += g.value;
    }
    // A, B, E are in units of 1/(L*T_n). No floating-point ratios.
    check(E === V.size*directScore + M*oldScore, "original error");
    check(A >= ones*gap && 3*ones >= q, "counted cells");
    if (3*gap <= L) check(2*A >= V.size*gap, "outer bound");
    if (3*gap >= L) check(9*A >= L*(q + 6*Math.max(0, p-2*q)), "middle bound");
    check(A <= B && B <= 54*A, "two groupings");
    check(B <= Math.min(8*gap*V.size, 2*L*(q+p)), "absolute upper bounds");
    if (n >= 5) {
        check(L-M >= prev.M, "missing extensions");
        const lhs = 18n*BigInt(A)*BigInt(prev.L) + 2n*BigInt(M)*BigInt(Math.abs(prev.E));
        const rhs = 3n*BigInt(prev.M)*BigInt(M)*BigInt(prev.L);
        check(lhs >= rhs, "adjacent lengths");
    }
    prev = {M, E, L};
    V = next;
}
console.log("Ulam identities and bounds passed at n=3..15, adjacent pairs from (4,5).");
