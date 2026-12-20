"use strict";

// Run with node mod3-one-bit-transitions/check.js. No dependencies.
function check(condition, label) {
    if (!condition) throw new Error(label);
}

const bits = ["0", "1"];
const rev = w => [...w].reverse().join("");
const opp = a => a === "0" ? "1" : "0";

function cuts(w, U) {
    const out = [];
    for (let i = 1; i < w.length; ++i) {
        const p = w.slice(0, i), q = w.slice(i);
        if (p !== q && U.has(p) && U.has(q)) out.push(i);
    }
    return out;
}

function endpoint(w, U) {
    const c = cuts(w, U);
    if (c.length !== 1) return "";
    if (c[0] === 1) return w.slice(1);
    if (c[0] === w.length-1) return w.slice(0, -1);
    return "";
}

// Only the supplied language through n is available here.
function predict(n, layer, U) {
    let K = 0, F = 0, S = 0, X = 0, G = 0, total = 0, short = 0;
    const finals = new Set();
    for (const x of layer) {
        const [i] = cuts(x, U);
        if (Math.min(i, n-i) <= 9) ++short;
        const allowed = [];
        for (const y of [x, rev(x)]) {
            const [old] = cuts(y, U);
            const good = new Set();
            for (const a of bits) {
                const c = cuts(y+a, U);
                check(c.includes(n), "intended first cut");
                if (c.includes(old)) continue;
                ++K;
                if (c.length > 1) { ++F; continue; }
                ++S;
                good.add(a);
            }
            allowed.push(good);
        }
        const [R, L] = allowed;
        X += 2*(R.size+L.size) - 2*R.size*L.size;
        for (let d = 0; d < 2; ++d) {
            const y = d === 0 ? x : rev(x);
            for (const a of allowed[d]) {
                const v = y+a;
                check(U.has(a+opp(a)), "opposite pair");
                const proposals = [[v+a, false]];
                for (const b of bits) {
                    if (!allowed[1-d].has(b)) proposals.push([b+v, true]);
                }
                for (const [w, switched] of proposals) {
                    ++total;
                    // Recompute any length n+1 test from shorter words.
                    const rivals = cuts(w, U).filter(i => i >= 2 && i <= n);
                    // For a repeat, the opposite endpoint can be legal too.
                    if (!switched && cuts(w.slice(1), U).length === 1) rivals.push(1);
                    for (const i of rivals) {
                        const cutOnParent = switched ? i-1 : i;
                        check(cutOnParent !== n, "fresh cut");
                        const p = v.slice(0, cutOnParent), q = v.slice(cutOnParent);
                        check(p === q || !U.has(p) || !U.has(q), "not previously legal");
                    }
                    if (rivals.length) { ++G; continue; }
                    const finalWord = d === 0 ? w : rev(w);
                    check(!finals.has(finalWord), "two distinct generating paths");
                    finals.add(finalWord);
                }
            }
        }
    }
    check(S === K-F && K >= short, "first-stage budget");
    check(total === S+X && X >= 0 && X <= 2*S, "second-stage budget");
    check(finals.size === S+X-G, "descendant identity");
    return {K, F, S, X, G, short, finals};
}

// Direct independent scan over all output strings, including ineligible ones.
const U = new Set(bits), layers = [[], bits], one = [0, 0];
for (let m = 2; m <= 16; ++m) {
    const layer = [];
    let count = 0;
    for (let v = 0; v < 2 ** m; ++v) {
        const w = v.toString(2).padStart(m, "0");
        const c = cuts(w, U);
        if (c.length !== 1) continue;
        layer.push(w);
        if (c[0] === 1 || c[0] === m-1) ++count;
    }
    for (const w of layer) U.add(w);
    layers.push(layer);
    one.push(count);
}

for (let m = 1; m <= 10; ++m) {
    const doubles = layers[m].filter(v => U.has(v+"0") && U.has(v+"1"));
    check(doubles.length === (m < 10 ? 0 : 2), "short child test");
}

for (let b = 3; b+3 <= 16; b += 4) {
    const w = "000" + "1".repeat(b);
    check(cuts(w, U).join(",") === "1,"+(b+2), "opposite endpoints");
    check(U.has(w.slice(0, -2)) && U.has(w.slice(2)), "two histories");
}

let leftProduct = 1n, rightProduct = 1n;
const T = n => BigInt(layers[n].length);
const B = n => T(n)*T(n)*T(n+1);
const small = new Set(bits);
console.log("n T_n short K F S X G C");
for (let n = 2; n <= 14; ++n) {
    for (const w of layers[n]) small.add(w);
    if (n < 4) continue;
    const {K,F,S,X,G,short,finals} = predict(n, layers[n], small);
    const direct = layers[n+2].filter(w => {
        const v = endpoint(w, U);
        return v && endpoint(v, U);
    });
    const C = finals.size;
    check(S === one[n+1] && C <= one[n+2], "output counts");
    check(C === direct.length && direct.every(w => finals.has(w)), "full set equality");
    check(C >= short-F-G && C <= 3*S, "budget inequalities");
    leftProduct *= T(n+1)*T(n+2);
    rightProduct *= T(n)*T(n);
    check(leftProduct*B(4) === rightProduct*B(n+1), "telescoping");
    console.log(n, layers[n].length, short, K, F, S, X, G, C);
}
console.log("All transition checks passed.");
