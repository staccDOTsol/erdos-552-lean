# erdos-552-lean

Standalone zero-import Lean 4.37.1 formalization of Parsons' upper bound and even-square parity tightening for the cycle-star Ramsey number `R(C_4, S_n)` (Erdos Problem #552).

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #552 asks to determine `R(C_4, S_n)` where `S_n = K_{1, n}` is the star on `n + 1` vertices. The full problem remains open.

This repository formalizes the classical elementary upper bound (Parsons 1975) and the exact even-square parity tightening in pure Lean `4.37.1` core (zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, standard axioms only):

- `Erdos552Parsons.sum_deg_even`: handshaking lemma `(sum_v deg G v) % 2 = 0` for any finite simple graph on `Fin N`. *(Note: header docstring line 14 refers to this theorem as `handshaking_even`.)*
- `Erdos552Parsons.c4_free_double_count`: `IsC4Free G -> sum_v deg G v * (deg G v - 1) <= N * (N - 1)`.
- `Erdos552Parsons.parsons_sq_bound`: `IsC4Free G -> not HasComplementStar G n -> n < N -> (N - n - 1)^2 <= n`.
- `Erdos552Parsons.parsons_upper`: for all `n, s` with `n < s * s`, every `C_4`-free graph on `N = n + s + 1` vertices contains a star `S_n` in its complement (`R(C_4, S_n) <= n + ceil(sqrt(n)) + 1`).
- `Erdos552Parsons.parsons_even_sq_tight`: for all even `t >= 2`, every `C_4`-free graph on `N = t^2 + t + 1` vertices contains a star `S_{t^2}` in its complement (tightening `t^2 + t + 2` to `t^2 + t + 1` because equality forces a `(t + 1)`-regular graph on `t^2 + t + 1` vertices, contradicting the handshaking lemma since both `t^2 + t + 1` and `t + 1` are odd).

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos552Parsons.lean
shasum -a 256 -c SHA256SUMS.txt
```

Axiom audit output:

- `Erdos552Parsons.sum_deg_even`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Parsons.c4_free_double_count`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Parsons.parsons_sq_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Parsons.parsons_upper`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552Parsons.parsons_even_sq_tight`: `[propext, Classical.choice, Quot.sound]`

Zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero errors, zero warnings.

## License

MIT. See [LICENSE](LICENSE).
