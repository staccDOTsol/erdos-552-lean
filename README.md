# erdos-552-lean

Standalone zero-import Lean 4.37.1 formalization of Parsons' upper bound, even-square parity tightening, and the Erdos-Renyi polarity-graph lower bound for the cycle-star Ramsey number `R(C_4, S_n)` (Erdos Problem #552).

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #552 asks to determine `R(C_4, S_n)` where `S_n = K_{1, n}` is the star on `n + 1` vertices. The full problem remains open.

This repository contains two standalone pure Lean `4.37.1` core files (zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, standard axioms only):

### `Erdos552Parsons.lean` (Upper Bound & Even-Square Parity Tightening)

- `Erdos552Parsons.sum_deg_even`: handshaking lemma `(sum_v deg G v) % 2 = 0` for any finite simple graph on `Fin N`. *(Note: header docstring line 14 refers to this theorem as `handshaking_even`.)*
- `Erdos552Parsons.c4_free_double_count`: `IsC4Free G -> sum_v deg G v * (deg G v - 1) <= N * (N - 1)`.
- `Erdos552Parsons.parsons_sq_bound`: `IsC4Free G -> not HasComplementStar G n -> n < N -> (N - n - 1)^2 <= n`.
- `Erdos552Parsons.parsons_upper`: for all `n, s` with `n < s * s`, every `C_4`-free graph on `N = n + s + 1` vertices contains a star `S_n` in its complement (`R(C_4, S_n) <= n + ceil(sqrt(n)) + 1`).
- `Erdos552Parsons.parsons_even_sq_tight`: for all even `t >= 2`, every `C_4`-free graph on `N = t^2 + t + 1` vertices contains a star `S_{t^2}` in its complement (tightening `t^2 + t + 2` to `t^2 + t + 1` because equality forces a `(t + 1)`-regular graph on `t^2 + t + 1` vertices, contradicting the handshaking lemma since both `t^2 + t + 1` and `t + 1` are odd).

### `Erdos552Polarity.lean` (Polarity-Graph Lower Bound)

For every prime `p >= 2`, constructs the Erdos-Renyi orthogonal polarity graph `ER_p` on the `p^2 + p + 1` canonical points of `PG(2, F_p)`:

- `Erdos552Polarity.erGraph_isC4Free`: `ER_p` is `C_4`-free for all primes `p >= 2` (via 3D cross-product uniqueness over `F_p`).
- `Erdos552Polarity.erGraph_deg_ge`: every vertex in `ER_p` has degree at least `p` (via `Fin p` pigeonhole).
- `Erdos552Polarity.erdos552_polarity_lower_bound`: for all primes `p >= 2`, `(allPts p hp.1).length = p * p + p + 1`, `SimpleGraph_C4Free (erAdj (p := p))`, and every vertex has at least `p` distinct neighbors (so at most `p^2` non-neighbors, hence no complement star `S_{p^2 + 1}`, giving `R(C_4, S_{p^2 + 1}) >= p^2 + p + 2`). *(Note: header docstring line 19 mentions `erGraph_no_comp_star`, which is folded into `erdos552_polarity_lower_bound`.)*

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos552Parsons.lean
lean -DautoImplicit=false Erdos552Polarity.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output:

- `Erdos552Parsons.sum_deg_even`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Parsons.c4_free_double_count`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Parsons.parsons_sq_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Parsons.parsons_upper`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Parsons.parsons_even_sq_tight`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Polarity.erGraph_isC4Free`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Polarity.erGraph_deg_ge`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Polarity.erdos552_polarity_lower_bound`: `[propext, Classical.choice, Quot.sound]`

Zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero errors, zero warnings.

## License

MIT. See [LICENSE](LICENSE).
