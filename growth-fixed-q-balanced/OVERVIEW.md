# Smaller explicit offsets for moduli 5, 7 and 9

AI-generated and independently replayed in Lean 4.19.0, Std only. This
specialized construction improves the sufficient offsets from the general
theorem to 539 (mod 5), 731 (mod 7), and 347 (mod 9), with at least
1.142^(n−L) distinct Ulam words in each of the equal-sized subfamilies.
The offsets are not asserted optimal; the whole-language distribution is
not implied.

[Construction and replay](README-FixedQ.md) · [Independent replay log](independent-replay.log).
The four new modules were independently rebuilt against the exact pinned
historical growth and mod-6 builds. Endpoints use only `propext`,
`Classical.choice`, and `Quot.sound`.

From the repository root, run `bash growth-fixed-q-balanced/replay-from-repo.sh`
with Lean 4.19.0 on PATH or `LEAN_BIN` set. It first builds the source-verified
growth and mod-6 prerequisites, and then the four fixed-modulus modules.
