# Independent replay

- Compiler: official Lean 4.19.0 (commit `6caaee842e94`), Std only.
- Independently rebuilt all 24 new modules with warnings treated as errors,
  including all 17 finite certificate shards. The older 67-module growth base
  was checked against the pinned historical source manifest and reused from
  the independent clean rebuild of that exact base.
- `#print axioms UlamGrowth.BalancedSix.balanced_growth` reported only
  `propext`, `Classical.choice`, and `Quot.sound`.
- [Independent replay log](independent-replay.log), SHA-256
  `f4e100f3b68daa55782be9cba7edb37d3c09b77807d7ce653f434d1b6a93a2b6`.
- Original source archive SHA-256
  `c1493b34efe3e1bb10acdb2a963503f209f450256529deb485965e53abf222a9`.
  The files in [the original manifest](BalancedSixSources.sha256) are unchanged.
