> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-552-lean

Standalone zero-import Lean 4.37.1 formalization of Parsons' upper bound, even-square parity tightening, and the Erdos-Renyi polarity-graph lower bounds (for all primes `p >= 2`, all prime squares `q = p^2`, and all prime powers `q = p^r`) for the cycle-star Ramsey number `R(C_4, S_n)` (Erdos Problem #552).

Author: Jarett Dunn (`@staccoverflow`).

## Context and Exact Scope

Erdos Problem #552 asks to determine `R(C_4, S_n)` where `S_n = K_{1, n}` is the star on `n + 1` vertices. The full problem remains open.

This repository contains four standalone pure Lean `4.37.1` core files (zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, standard axioms only):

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

### `Erdos552PrimeSq.lean` (Prime-Square Polarity-Graph Lower Bound)

Extends `ER_p` from primes to all prime squares `q = p^2` (`q = 4, 9, 25, 49, 121, ...`) via a polymorphic `FinField` interface for `PG(2, F)` and an explicit construction of `F_{p^2} = F_p[alpha] / (alpha^2 = c*alpha + d)`:

- `Erdos552PrimeSq.erGraph_isC4Free`: `ER(K)` is `C_4`-free for any finite field `K` (3D cross-product uniqueness).
- `Erdos552PrimeSq.erGraph_deg_ge`: every vertex in `ER(K)` has degree at least `|K|` (pigeonhole on `K.elems`).
- `Erdos552PrimeSq.polarity_lower_bound`: generic `q^2 + q + 1` vertex count, `C_4`-freeness, and minimum degree `>= q` for any finite field `K` of order `q`.
- `Erdos552PrimeSq.exists_irredQuad`: every prime `p >= 2` admits an irreducible quadratic `x^2 - c*x - d` over `F_p` (`x^2 - x - 1` for `p = 2`, non-residue via `pigeonhole_fin` for odd `p >= 3`).
- `Erdos552PrimeSq.erdos552_prime_sq_lower_bound`: for all primes `p >= 2`, constructs `K : FinField (Fq2 p)` of order `q = p^2` with `|allPts K| = p^4 + p^2 + 1`, `C_4`-free, and minimum degree `>= p^2` (`R(C_4, S_{p^4 + 1}) >= p^4 + p^2 + 2`).

### `Erdos552PrimePow.lean` (All Prime Powers `q = p^r` From Scratch)

Constructs Galois fields `GF(p^r)` completely from scratch in pure Lean `4.37.1` core (zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`) and instantiates `ER_q` over `PG(2, F_q)` for every prime power `q = p^r` (`p >= 2` prime, `r >= 1`):

- Prime field `fpField` of characteristic `p`, binomial theorem (`binom_pow`), and Frobenius endomorphism (`frob_pow_add`).
- Polynomial ring over any `FinField`: Euclidean `divMod`, Bezout / extended GCD, irreducible factorization, quotient field `K[X] / (f)`, and `FieldHom`.
- `Erdos552PrimePow.exists_splitting_field`: existence of a splitting field for any nonzero polynomial over any finite field.
- Formal derivative product rule (`eval_deriv_mul`), separability of `X^{p^r} - X` (`deriv = -1` in characteristic `p`), and fixed subfield `SubF` (`GF(p^r)` of exact cardinality `p^r`).
- `Erdos552PrimePow.erGraph_isC4Free`, `Erdos552PrimePow.erGraph_deg_ge`, `Erdos552PrimePow.polarity_lower_bound`: generic `q^2 + q + 1` vertex count, `C_4`-freeness, and minimum degree `>= q`.
- `Erdos552PrimePow.erdos552_prime_pow_lower_bound`: for ALL primes `p >= 2` and ALL `r >= 1`, putting `q = p^r`, there exists a finite field `K` of order `q` whose orthogonal polarity graph `ER_q` has `q^2 + q + 1` vertices, is `C_4`-free, and has minimum degree `>= q` (`R(C_4, S_{q^2 + 1}) >= q^2 + q + 2`).

## Verification

Toolchain: Lean `4.37.1`.

```sh
lean -DautoImplicit=false Erdos552Parsons.lean
lean -DautoImplicit=false Erdos552Polarity.lean
lean -DautoImplicit=false Erdos552PrimeSq.lean
lean -DautoImplicit=false Erdos552PrimePow.lean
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
- `Erdos552PrimeSq.erGraph_isC4Free`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552PrimeSq.erGraph_deg_ge`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552PrimeSq.polarity_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552PrimeSq.exists_irredQuad`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552PrimeSq.erdos552_prime_sq_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552PrimePow.erGraph_isC4Free`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552PrimePow.erGraph_deg_ge`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552PrimePow.polarity_lower_bound`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552PrimePow.exists_splitting_field`: `[propext, Classical.choice, Quot.sound]`
- `Erdos552PrimePow.erdos552_prime_pow_lower_bound`: `[propext, Classical.choice, Quot.sound]`

Zero imports, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero errors, zero warnings.

## License

MIT. See [LICENSE](LICENSE).
