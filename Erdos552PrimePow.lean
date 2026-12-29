/-
Erdos #552 (Erdos-Renyi orthogonal polarity graph ER_q over PG(2, F_q)):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Extends Erdos552Polarity.lean (primes q = p) and Erdos552PrimeSq.lean
(prime squares q = p^2) to ALL prime powers q = p^r (p >= 2 prime, r >= 1):
  1. Abstract finite field `FinField` + `PG(2, F)` + `ER(F)` on q^2 + q + 1 vertices:
       - `erGraph_isC4Free`: C_4-free via 3D cross product over F.
       - `erGraph_deg_ge`: deg(v) >= q for every vertex v.
       - `polarity_lower_bound`: q^2 + q + 1 vertices, C_4-free, deg >= q.
  2. Polynomials over any `FinField K`: Euclidean division, Bezout's identity
     via extended GCD, formal derivative, and evaluation.
  3. Quotient field `K[X] / (f)` for irreducible `f` of degree >= 1, with exact
     cardinality `|K| ^ (deg f)`.
  4. Splitting field of `X^{p^r} - X` over `F_p`, Frobenius endomorphism in
     characteristic `p`, and extraction of the fixed subfield `GF(p^r)` of
     exact cardinality `p^r`.
  5. Main theorem `erdos552_prime_pow_lower_bound`: for ALL primes p >= 2 and
     ALL r >= 1, putting q = p^r, there exists a C_4-free graph on q^2 + q + 1
     vertices with minimum degree >= q (hence no complement star S_{q^2 + 1},
     proving R(C_4, S_{q^2 + 1}) >= q^2 + q + 2 for EVERY prime power q).
-/

namespace Erdos552PrimePow

/-! ### Section 1: Abstract finite field interface -/

structure FinField (F : Type) where
  zero : F
  one : F
  add : F -> F -> F
  sub : F -> F -> F
  neg : F -> F
  mul : F -> F -> F
  inv : F -> F
  elems : List F
  elems_nodup : elems.Nodup
  mem_elems : ∀ x : F, x ∈ elems
  one_ne_zero : one ≠ zero
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  sub_eq_add_neg : ∀ a b, sub a b = add a (neg b)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_inv : ∀ a, a ≠ zero -> mul a (inv a) = one

namespace FinField

variable {F : Type} (K : FinField F)

def pow (a : F) : Nat -> F
  | 0 => K.one
  | n + 1 => K.mul (pow a n) a

def ofNat : Nat -> F
  | 0 => K.zero
  | n + 1 => K.add (ofNat n) K.one

theorem pow_zero (a : F) : K.pow a 0 = K.one := rfl
theorem pow_succ (a : F) (n : Nat) : K.pow a (n + 1) = K.mul (K.pow a n) a := rfl

theorem neg_add_cancel (a : F) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm]; exact K.add_neg a

theorem add_left_cancel {a b c : F} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (fun t => K.add (K.neg a) t) h
  rw [← K.add_assoc, K.neg_add_cancel, K.zero_add,
      ← K.add_assoc, K.neg_add_cancel, K.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact K.add_left_cancel h

theorem add_sub_cancel (a b : F) : K.add (K.sub a b) b = a := by
  rw [K.sub_eq_add_neg, K.add_assoc, K.neg_add_cancel, K.add_zero]

theorem sub_add_cancel (a b : F) : K.sub (K.add a b) b = a := by
  rw [K.sub_eq_add_neg, K.add_assoc, K.add_neg, K.add_zero]

theorem sub_eq_zero_of_eq {a b : F} (h : a = b) : K.sub a b = K.zero := by
  subst h; rw [K.sub_eq_add_neg, K.add_neg]

theorem eq_of_sub_eq_zero {a b : F} (h : K.sub a b = K.zero) : a = b := by
  have h1 := congrArg (fun t => K.add t b) h
  rw [K.add_sub_cancel, K.zero_add] at h1
  exact h1

theorem mul_neg (a b : F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a (K.neg b)) (K.mul a b) = K.add (K.neg (K.mul a b)) (K.mul a b) := by
    rw [← K.mul_add, K.neg_add_cancel, K.mul_zero, K.neg_add_cancel]
  exact K.add_right_cancel h

theorem neg_mul (a b : F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, K.mul_neg, K.mul_comm]

theorem neg_zero : K.neg K.zero = K.zero := by
  have h := K.add_neg K.zero
  rw [K.zero_add] at h; exact h

theorem neg_neg (a : F) : K.neg (K.neg a) = a := by
  have h : K.add (K.neg a) (K.neg (K.neg a)) = K.add (K.neg a) a := by
    rw [K.add_neg, K.neg_add_cancel]
  exact K.add_left_cancel h

theorem mul_sub (a b c : F) : K.mul a (K.sub b c) = K.sub (K.mul a b) (K.mul a c) := by
  rw [K.sub_eq_add_neg, K.mul_add, K.mul_neg, ← K.sub_eq_add_neg]

theorem sub_mul (a b c : F) : K.mul (K.sub a b) c = K.sub (K.mul a c) (K.mul b c) := by
  rw [K.sub_eq_add_neg, K.add_mul, K.neg_mul, ← K.sub_eq_add_neg]

theorem inv_mul {a : F} (ha : a ≠ K.zero) : K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm]; exact K.mul_inv a ha

theorem mul_eq_zero {a b : F} (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (fun t => K.mul (K.inv a) t) h
    rw [← K.mul_assoc, K.inv_mul ha, K.one_mul, K.mul_zero] at h1
    exact h1

theorem mul_left_cancel {a b c : F} (ha : a ≠ K.zero) (h : K.mul a b = K.mul a c) : b = c := by
  have h1 := congrArg (fun t => K.mul (K.inv a) t) h
  rw [← K.mul_assoc, K.inv_mul ha, K.one_mul, ← K.mul_assoc, K.inv_mul ha, K.one_mul] at h1
  exact h1

theorem eq_of_sub_eq_sub_add (t1 t2 t3 t4 t5 : F)
    (h1 : K.add (K.add t4 t1) t5 = K.zero)
    (h2 : K.add (K.add t3 t2) t5 = K.zero) :
    K.sub t1 t2 = K.sub t3 t4 := by
  have heq : K.add (K.add t4 t1) t5 = K.add (K.add t3 t2) t5 := by rw [h1, h2]
  have h12 : K.add t4 t1 = K.add t3 t2 := K.add_right_cancel heq
  apply K.add_right_cancel (c := K.add t2 t4)
  calc K.add (K.sub t1 t2) (K.add t2 t4)
      = K.add (K.add (K.sub t1 t2) t2) t4 := by rw [← K.add_assoc]
    _ = K.add t1 t4 := by rw [K.add_sub_cancel]
    _ = K.add t4 t1 := K.add_comm t1 t4
    _ = K.add t3 t2 := h12
    _ = K.add t2 t3 := K.add_comm t3 t2
    _ = K.add t2 (K.add (K.sub t3 t4) t4) := by rw [K.add_sub_cancel]
    _ = K.add (K.add t2 (K.sub t3 t4)) t4 := by rw [← K.add_assoc]
    _ = K.add (K.add (K.sub t3 t4) t2) t4 := by rw [K.add_comm t2 (K.sub t3 t4)]
    _ = K.add (K.sub t3 t4) (K.add t2 t4) := by rw [K.add_assoc]

theorem pow_add (a : F) (m n : Nat) : K.pow a (m + n) = K.mul (K.pow a m) (K.pow a n) := by
  induction n with
  | zero => simp [pow, K.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, pow_succ, ih, pow_succ, K.mul_assoc]

theorem pow_mul (a : F) (m n : Nat) : K.pow a (m * n) = K.pow (K.pow a m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [Nat.mul_succ, K.pow_add, ih, pow_succ]

theorem mul_pow (a b : F) (n : Nat) : K.pow (K.mul a b) n = K.mul (K.pow a n) (K.pow b n) := by
  induction n with
  | zero => simp [pow, K.one_mul]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    calc K.mul (K.mul (K.pow a n) (K.pow b n)) (K.mul a b)
        = K.mul (K.pow a n) (K.mul (K.pow b n) (K.mul a b)) := K.mul_assoc ..
      _ = K.mul (K.pow a n) (K.mul a (K.mul (K.pow b n) b)) := by
          congr 1; rw [← K.mul_assoc, K.mul_comm (K.pow b n) a, K.mul_assoc]
      _ = K.mul (K.mul (K.pow a n) a) (K.mul (K.pow b n) b) := (K.mul_assoc ..).symm

theorem one_pow (n : Nat) : K.pow K.one n = K.one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, K.one_mul]

theorem zero_pow {n : Nat} (hn : 0 < n) : K.pow K.zero n = K.zero := by
  cases n with
  | zero => omega
  | succ n => rw [pow_succ, K.mul_zero]

theorem ofNat_add (m n : Nat) : K.ofNat (m + n) = K.add (K.ofNat m) (K.ofNat n) := by
  induction n with
  | zero => simp [ofNat, K.add_zero]
  | succ n ih => rw [Nat.add_succ, ofNat, ih, ofNat, K.add_assoc]

theorem ofNat_mul (m n : Nat) : K.ofNat (m * n) = K.mul (K.ofNat m) (K.ofNat n) := by
  induction n with
  | zero => simp [ofNat, K.mul_zero]
  | succ n ih => rw [Nat.mul_succ, K.ofNat_add, ih, ofNat, K.mul_add, K.mul_one]

theorem neg_of_add_eq_zero {a b : F} (h : K.add a b = K.zero) : K.neg a = b := by
  apply K.add_left_cancel (a := a)
  rw [K.add_neg, h]

theorem neg_pow_even_odd (a : F) (n : Nat) :
    K.pow (K.neg a) n = if n % 2 = 0 then K.pow a n else K.neg (K.pow a n) := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    rw [pow_succ, ih]
    by_cases h : n % 2 = 0
    · have h1 : (n + 1) % 2 ≠ 0 := by omega
      simp [h, h1, K.mul_neg, pow_succ]
    · have h1 : (n + 1) % 2 = 0 := by omega
      simp only [h, h1, ite_false, ite_true, K.neg_mul, K.mul_neg, K.neg_neg, pow_succ]

end FinField

/-! ### Section 2: Projective plane `PG(2, F)` and orthogonal polarity graph `ER(F)` -/

structure Pt (F : Type) (K : FinField F) where
  x : F
  y : F
  z : F
  canon : x = K.one ∨ (x = K.zero ∧ y = K.one) ∨ (x = K.zero ∧ y = K.zero ∧ z = K.one)

namespace Pt

variable {F : Type} {K : FinField F}

theorem ext {u v : Pt F K} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp only at hx hy hz; subst hx hy hz; rfl

theorem not_all_zero (u : Pt F K) : u.x ≠ K.zero ∨ u.y ≠ K.zero ∨ u.z ≠ K.zero := by
  rcases u.canon with hx | ⟨_, hy⟩ | ⟨_, _, hz⟩
  · exact Or.inl (hx ▸ K.one_ne_zero)
  · exact Or.inr (Or.inl (hy ▸ K.one_ne_zero))
  · exact Or.inr (Or.inr (hz ▸ K.one_ne_zero))

end Pt

def dot {F : Type} (K : FinField F) (ax ay az bx by_ bz : F) : F :=
  K.add (K.add (K.mul ax bx) (K.mul ay by_)) (K.mul az bz)

def crossX {F : Type} (K : FinField F) (ay az by_ bz : F) : F :=
  K.sub (K.mul ay bz) (K.mul az by_)

def crossY {F : Type} (K : FinField F) (ax az bx bz : F) : F :=
  K.sub (K.mul az bx) (K.mul ax bz)

def crossZ {F : Type} (K : FinField F) (ax ay bx by_ : F) : F :=
  K.sub (K.mul ax by_) (K.mul ay bx)

def ortho {F : Type} (K : FinField F) (u v : Pt F K) : Prop :=
  dot K u.x u.y u.z v.x v.y v.z = K.zero

def erAdj {F : Type} (K : FinField F) (u v : Pt F K) : Prop :=
  u ≠ v ∧ ortho K u v

def SimpleGraph_C4Free {V : Type} (adj : V -> V -> Prop) : Prop :=
  ∀ u1 u2 v1 v2 : V,
    u1 ≠ u2 -> v1 ≠ v2 ->
    adj u1 v1 -> adj u1 v2 -> adj u2 v1 -> adj u2 v2 -> False

theorem eq_of_scaled {F : Type} (K : FinField F) (u v : Pt F K) {t : F} (ht : t ≠ K.zero)
    (hx : u.x = K.mul t v.x) (hy : u.y = K.mul t v.y) (hz : u.z = K.mul t v.z) : u = v := by
  have ht1 : ∀ (a b : F), a = K.one -> b = K.one -> a = K.mul t b -> t = K.one := by
    intro a b ha hb hab; rw [ha, hb, K.mul_one] at hab; exact hab.symm
  rcases u.canon with hux | ⟨hux, huy⟩ | ⟨hux, huy, huz⟩
  · rcases v.canon with hvx | ⟨hvx, _⟩ | ⟨hvx, _, _⟩
    · have ht' : t = K.one := ht1 u.x v.x hux hvx hx
      subst ht'; rw [K.one_mul] at hx hy hz; exact Pt.ext hx hy hz
    · rw [hux, hvx, K.mul_zero] at hx; exact absurd hx K.one_ne_zero
    · rw [hux, hvx, K.mul_zero] at hx; exact absurd hx K.one_ne_zero
  · rcases v.canon with hvx | ⟨_, hvy⟩ | ⟨_, hvy, _⟩
    · rw [hux, hvx, K.mul_one] at hx; exact absurd hx.symm ht
    · have ht' : t = K.one := ht1 u.y v.y huy hvy hy
      subst ht'; rw [K.one_mul] at hx hy hz; exact Pt.ext hx hy hz
    · rw [huy, hvy, K.mul_zero] at hy; exact absurd hy K.one_ne_zero
  · rcases v.canon with hvx | ⟨_, hvy⟩ | ⟨_, _, hvz⟩
    · rw [hux, hvx, K.mul_one] at hx; exact absurd hx.symm ht
    · rw [huy, hvy, K.mul_one] at hy; exact absurd hy.symm ht
    · have ht' : t = K.one := ht1 u.z v.z huz hvz hz
      subst ht'; rw [K.one_mul] at hx hy hz; exact Pt.ext hx hy hz

theorem cross_parallel {F : Type} (K : FinField F) (a b w : Pt F K)
    (ha : ortho K a w) (hb : ortho K b w) :
    K.mul (crossX K a.y a.z b.y b.z) w.y = K.mul (crossY K a.x a.z b.x b.z) w.x ∧
    K.mul (crossX K a.y a.z b.y b.z) w.z = K.mul (crossZ K a.x a.y b.x b.y) w.x ∧
    K.mul (crossY K a.x a.z b.x b.z) w.z = K.mul (crossZ K a.x a.y b.x b.y) w.y := by
  unfold ortho dot at ha hb
  have hxy : K.mul (crossX K a.y a.z b.y b.z) w.y = K.mul (crossY K a.x a.z b.x b.z) w.x := by
    unfold crossX crossY
    rw [K.sub_mul, K.sub_mul, K.mul_assoc a.y b.z w.y]
    apply K.eq_of_sub_eq_sub_add
      (t1 := K.mul a.y (K.mul b.z w.y))
      (t2 := K.mul (K.mul a.z b.y) w.y)
      (t3 := K.mul (K.mul a.z b.x) w.x)
      (t4 := K.mul (K.mul a.x b.z) w.x)
      (t5 := K.mul b.z (K.mul a.z w.z))
    · have h := congrArg (fun t => K.mul b.z t) ha
      rw [K.mul_zero] at h; simp only [K.mul_add] at h
      have h1 : K.mul b.z (K.mul a.x w.x) = K.mul (K.mul a.x b.z) w.x := by
        rw [← K.mul_assoc, K.mul_comm b.z a.x]
      have h2 : K.mul b.z (K.mul a.y w.y) = K.mul a.y (K.mul b.z w.y) := by
        rw [← K.mul_assoc, K.mul_comm b.z a.y, K.mul_assoc]
      rw [h1, h2] at h; exact h
    · have h := congrArg (fun t => K.mul a.z t) hb
      rw [K.mul_zero] at h; simp only [K.mul_add] at h
      have h1 : K.mul a.z (K.mul b.x w.x) = K.mul (K.mul a.z b.x) w.x := (K.mul_assoc ..).symm
      have h2 : K.mul a.z (K.mul b.y w.y) = K.mul (K.mul a.z b.y) w.y := (K.mul_assoc ..).symm
      have h3 : K.mul a.z (K.mul b.z w.z) = K.mul b.z (K.mul a.z w.z) := by
        rw [← K.mul_assoc, K.mul_comm a.z b.z, K.mul_assoc]
      rw [h1, h2, h3] at h; exact h
  have hxz : K.mul (crossX K a.y a.z b.y b.z) w.z = K.mul (crossZ K a.x a.y b.x b.y) w.x := by
    unfold crossX crossZ
    rw [K.sub_mul, K.sub_mul]
    apply K.eq_of_sub_eq_sub_add
      (t1 := K.mul (K.mul a.y b.z) w.z)
      (t2 := K.mul (K.mul a.z b.y) w.z)
      (t3 := K.mul (K.mul a.x b.y) w.x)
      (t4 := K.mul (K.mul a.y b.x) w.x)
      (t5 := K.mul a.y (K.mul b.y w.y))
    · have h := congrArg (fun t => K.mul a.y t) hb
      rw [K.mul_zero] at h; simp only [K.mul_add] at h
      have h1 : K.mul a.y (K.mul b.x w.x) = K.mul (K.mul a.y b.x) w.x := (K.mul_assoc ..).symm
      have h2 : K.mul a.y (K.mul b.z w.z) = K.mul (K.mul a.y b.z) w.z := (K.mul_assoc ..).symm
      rw [h1, h2, K.add_assoc, K.add_comm (K.mul a.y (K.mul b.y w.y)), ← K.add_assoc] at h
      exact h
    · have h := congrArg (fun t => K.mul b.y t) ha
      rw [K.mul_zero] at h; simp only [K.mul_add] at h
      have h1 : K.mul b.y (K.mul a.x w.x) = K.mul (K.mul a.x b.y) w.x := by
        rw [← K.mul_assoc, K.mul_comm b.y a.x]
      have h2 : K.mul b.y (K.mul a.y w.y) = K.mul a.y (K.mul b.y w.y) := by
        rw [← K.mul_assoc, K.mul_comm b.y a.y, K.mul_assoc]
      have h3 : K.mul b.y (K.mul a.z w.z) = K.mul (K.mul a.z b.y) w.z := by
        rw [← K.mul_assoc, K.mul_comm b.y a.z]
      rw [h1, h2, h3, K.add_assoc, K.add_comm (K.mul a.y (K.mul b.y w.y)), ← K.add_assoc] at h
      exact h
  have hyz : K.mul (crossY K a.x a.z b.x b.z) w.z = K.mul (crossZ K a.x a.y b.x b.y) w.y := by
    unfold crossY crossZ
    rw [K.sub_mul, K.sub_mul]
    apply K.eq_of_sub_eq_sub_add
      (t1 := K.mul (K.mul a.z b.x) w.z)
      (t2 := K.mul (K.mul a.x b.z) w.z)
      (t3 := K.mul (K.mul a.x b.y) w.y)
      (t4 := K.mul (K.mul a.y b.x) w.y)
      (t5 := K.mul b.x (K.mul a.x w.x))
    · have h := congrArg (fun t => K.mul b.x t) ha
      rw [K.mul_zero] at h; simp only [K.mul_add] at h
      have h1 : K.mul b.x (K.mul a.y w.y) = K.mul (K.mul a.y b.x) w.y := by
        rw [← K.mul_assoc, K.mul_comm b.x a.y]
      have h2 : K.mul b.x (K.mul a.z w.z) = K.mul (K.mul a.z b.x) w.z := by
        rw [← K.mul_assoc, K.mul_comm b.x a.z]
      rw [K.add_comm (K.mul b.x (K.mul a.x w.x)), K.add_assoc,
          K.add_comm (K.mul b.x (K.mul a.x w.x)), ← K.add_assoc, h1, h2] at h
      exact h
    · have h := congrArg (fun t => K.mul a.x t) hb
      rw [K.mul_zero] at h; simp only [K.mul_add] at h
      have h1 : K.mul a.x (K.mul b.x w.x) = K.mul b.x (K.mul a.x w.x) := by
        rw [← K.mul_assoc, K.mul_comm a.x b.x, K.mul_assoc]
      have h2 : K.mul a.x (K.mul b.y w.y) = K.mul (K.mul a.x b.y) w.y := (K.mul_assoc ..).symm
      have h3 : K.mul a.x (K.mul b.z w.z) = K.mul (K.mul a.x b.z) w.z := (K.mul_assoc ..).symm
      rw [K.add_comm (K.mul a.x (K.mul b.x w.x)), K.add_assoc,
          K.add_comm (K.mul a.x (K.mul b.x w.x)), ← K.add_assoc, h1, h2, h3] at h
      exact h
  exact ⟨hxy, hxz, hyz⟩

theorem eq_of_both_parallel {F : Type} (K : FinField F) (u v : Pt F K)
    {cx cy cz : F} (hcnz : cx ≠ K.zero ∨ cy ≠ K.zero ∨ cz ≠ K.zero)
    (hu : K.mul cx u.y = K.mul cy u.x ∧ K.mul cx u.z = K.mul cz u.x ∧ K.mul cy u.z = K.mul cz u.y)
    (hv : K.mul cx v.y = K.mul cy v.x ∧ K.mul cx v.z = K.mul cz v.x ∧ K.mul cy v.z = K.mul cz v.y) :
    u = v := by
  have h1 := hu.1; have h2 := hu.2.1; have h3 := hu.2.2
  have g1 := hv.1; have g2 := hv.2.1; have g3 := hv.2.2
  by_cases hcx : cx ≠ K.zero
  · have hux_nz : u.x ≠ K.zero := by
      intro hux; rw [hux, K.mul_zero] at h1 h2
      have huy := (K.mul_eq_zero h1).resolve_left hcx
      have huz := (K.mul_eq_zero h2).resolve_left hcx
      rcases u.not_all_zero with hx | hy | hz <;> contradiction
    have hvx_nz : v.x ≠ K.zero := by
      intro hvx; rw [hvx, K.mul_zero] at g1 g2
      have hvy := (K.mul_eq_zero g1).resolve_left hcx
      have hvz := (K.mul_eq_zero g2).resolve_left hcx
      rcases v.not_all_zero with hx | hy | hz <;> contradiction
    let t := K.mul u.x (K.inv v.x)
    have ht : t ≠ K.zero := fun h0 => by
      rcases K.mul_eq_zero h0 with hx | hi
      · exact hux_nz hx
      · have := K.mul_inv v.x hvx_nz; rw [hi, K.mul_zero] at this; exact K.one_ne_zero this.symm
    have hx : u.x = K.mul t v.x := by
      show u.x = K.mul (K.mul u.x (K.inv v.x)) v.x
      rw [K.mul_assoc, K.inv_mul hvx_nz, K.mul_one]
    have hy : u.y = K.mul t v.y := K.mul_left_cancel hcx <| calc
      K.mul cx u.y = K.mul cy u.x := h1
      _ = K.mul cy (K.mul t v.x) := by rw [← hx]
      _ = K.mul t (K.mul cy v.x) := by rw [← K.mul_assoc, K.mul_comm cy t, K.mul_assoc]
      _ = K.mul t (K.mul cx v.y) := by rw [g1]
      _ = K.mul cx (K.mul t v.y) := by rw [← K.mul_assoc, K.mul_comm t cx, K.mul_assoc]
    have hz : u.z = K.mul t v.z := K.mul_left_cancel hcx <| calc
      K.mul cx u.z = K.mul cz u.x := h2
      _ = K.mul cz (K.mul t v.x) := by rw [← hx]
      _ = K.mul t (K.mul cz v.x) := by rw [← K.mul_assoc, K.mul_comm cz t, K.mul_assoc]
      _ = K.mul t (K.mul cx v.z) := by rw [g2]
      _ = K.mul cx (K.mul t v.z) := by rw [← K.mul_assoc, K.mul_comm t cx, K.mul_assoc]
    exact eq_of_scaled K u v ht hx hy hz
  · have hcx0 : cx = K.zero := Classical.byContradiction hcx
    rw [hcx0, K.zero_mul] at h1 h2 g1 g2
    by_cases hcy : cy ≠ K.zero
    · have hux0 := (K.mul_eq_zero h1.symm).resolve_left hcy
      have hvx0 := (K.mul_eq_zero g1.symm).resolve_left hcy
      have huy_nz : u.y ≠ K.zero := by
        intro huy; rw [huy, K.mul_zero] at h3
        have huz := (K.mul_eq_zero h3).resolve_left hcy
        rcases u.not_all_zero with hx | hy | hz <;> contradiction
      have hvy_nz : v.y ≠ K.zero := by
        intro hvy; rw [hvy, K.mul_zero] at g3
        have hvz := (K.mul_eq_zero g3).resolve_left hcy
        rcases v.not_all_zero with hx | hy | hz <;> contradiction
      let t := K.mul u.y (K.inv v.y)
      have ht : t ≠ K.zero := fun h0 => by
        rcases K.mul_eq_zero h0 with hy | hi
        · exact huy_nz hy
        · have := K.mul_inv v.y hvy_nz; rw [hi, K.mul_zero] at this; exact K.one_ne_zero this.symm
      have hx : u.x = K.mul t v.x := by rw [hux0, hvx0, K.mul_zero]
      have hy : u.y = K.mul t v.y := by
        show u.y = K.mul (K.mul u.y (K.inv v.y)) v.y
        rw [K.mul_assoc, K.inv_mul hvy_nz, K.mul_one]
      have hz : u.z = K.mul t v.z := K.mul_left_cancel hcy <| calc
        K.mul cy u.z = K.mul cz u.y := h3
        _ = K.mul cz (K.mul t v.y) := by rw [← hy]
        _ = K.mul t (K.mul cz v.y) := by rw [← K.mul_assoc, K.mul_comm cz t, K.mul_assoc]
        _ = K.mul t (K.mul cy v.z) := by rw [g3]
        _ = K.mul cy (K.mul t v.z) := by rw [← K.mul_assoc, K.mul_comm t cy, K.mul_assoc]
      exact eq_of_scaled K u v ht hx hy hz
    · have hcy0 : cy = K.zero := Classical.byContradiction hcy
      have hcz : cz ≠ K.zero := by
        rcases hcnz with hx | hy | hz
        · exact absurd hcx0 hx
        · exact absurd hcy0 hy
        · exact hz
      rw [hcy0, K.zero_mul] at h3 g3
      have hux0 := (K.mul_eq_zero h2.symm).resolve_left hcz
      have huy0 := (K.mul_eq_zero h3.symm).resolve_left hcz
      have hvx0 := (K.mul_eq_zero g2.symm).resolve_left hcz
      have hvy0 := (K.mul_eq_zero g3.symm).resolve_left hcz
      have huz1 : u.z = K.one := by
        rcases u.canon with hx | ⟨_, hy⟩ | ⟨_, _, hz⟩
        · exact absurd (hux0.symm.trans hx) K.one_ne_zero.symm
        · exact absurd (huy0.symm.trans hy) K.one_ne_zero.symm
        · exact hz
      have hvz1 : v.z = K.one := by
        rcases v.canon with hx | ⟨_, hy⟩ | ⟨_, _, hz⟩
        · exact absurd (hvx0.symm.trans hx) K.one_ne_zero.symm
        · exact absurd (hvy0.symm.trans hy) K.one_ne_zero.symm
        · exact hz
      exact Pt.ext (hux0.trans hvx0.symm) (huy0.trans hvy0.symm) (huz1.trans hvz1.symm)

theorem erGraph_isC4Free {F : Type} (K : FinField F) : SimpleGraph_C4Free (erAdj K) := by
  intro u1 u2 v1 v2 hu hv h11 h12 h21 h22
  have hcp1 := cross_parallel K u1 u2 v1 h11.2 h21.2
  have hcp2 := cross_parallel K u1 u2 v2 h12.2 h22.2
  by_cases hcnz : crossX K u1.y u1.z u2.y u2.z ≠ K.zero ∨
                  crossY K u1.x u1.z u2.x u2.z ≠ K.zero ∨
                  crossZ K u1.x u1.y u2.x u2.y ≠ K.zero
  · exact hv (eq_of_both_parallel K v1 v2 hcnz hcp1 hcp2)
  · have hx0 : K.mul u1.y u2.z = K.mul u1.z u2.y :=
      K.eq_of_sub_eq_zero (Classical.byContradiction fun h => hcnz (Or.inl h))
    have hy0 : K.mul u1.z u2.x = K.mul u1.x u2.z :=
      K.eq_of_sub_eq_zero (Classical.byContradiction fun h => hcnz (Or.inr (Or.inl h)))
    have hz0 : K.mul u1.x u2.y = K.mul u1.y u2.x :=
      K.eq_of_sub_eq_zero (Classical.byContradiction fun h => hcnz (Or.inr (Or.inr h)))
    exact hu (eq_of_both_parallel K u1 u2 u1.not_all_zero
      ⟨K.mul_comm _ _, K.mul_comm _ _, K.mul_comm _ _⟩
      ⟨hz0, hy0.symm, hx0⟩)

def allPts {F : Type} (K : FinField F) : List (Pt F K) :=
  let affine := K.elems.flatMap fun y =>
    K.elems.map fun z =>
      { x := K.one, y := y, z := z, canon := Or.inl rfl }
  let lineInf := K.elems.map fun z =>
    { x := K.zero, y := K.one, z := z, canon := Or.inr (Or.inl ⟨rfl, rfl⟩) }
  let pInf : Pt F K :=
    { x := K.zero, y := K.zero, z := K.one, canon := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩) }
  pInf :: (lineInf ++ affine)

theorem length_flatMap_const {A B : Type} (xs : List A) (f : A -> List B) (k : Nat)
    (hk : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, hk x, ih, Nat.succ_mul, Nat.add_comm]

theorem length_allPts {F : Type} (K : FinField F) :
    (allPts K).length = K.elems.length * K.elems.length + K.elems.length + 1 := by
  unfold allPts
  simp only [List.length_cons, List.length_append, List.length_map]
  rw [length_flatMap_const K.elems _ K.elems.length (fun _ => by simp)]
  omega

theorem map_nodup_of_inj {A B : Type} {f : A -> B} (hinj : ∀ a b, f a = f b -> a = b)
    {xs : List A} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hx (hinj y x hfy ▸ hy)

theorem exists_ortho_pt_count {F : Type} (K : FinField F) (v : Pt F K) :
    ∃ L : List (Pt F K), L.Nodup ∧ K.elems.length + 1 <= L.length ∧
      ∀ w, w ∈ L -> ortho K v w := by
  by_cases hvz : v.z ≠ K.zero
  · let f1 : F -> Pt F K := fun s =>
      { x := K.one, y := s,
        z := K.mul (K.neg (K.add v.x (K.mul v.y s))) (K.inv v.z),
        canon := Or.inl rfl }
    let w0 : Pt F K :=
      { x := K.zero, y := K.one,
        z := K.mul (K.neg v.y) (K.inv v.z),
        canon := Or.inr (Or.inl ⟨rfl, rfl⟩) }
    refine ⟨w0 :: K.elems.map f1, ?_, by simp, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hmem; rcases List.mem_map.mp hmem with ⟨_, _, hs⟩
        exact K.one_ne_zero (congrArg Pt.x hs)
      · exact map_nodup_of_inj (fun _ _ h => congrArg Pt.y h) K.elems_nodup
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · unfold ortho dot w0; simp only [K.mul_zero, K.zero_add, K.mul_one]
        rw [← K.mul_assoc, K.mul_comm v.z (K.neg v.y), K.mul_assoc, K.mul_inv v.z hvz,
            K.mul_one, K.add_neg]
      · rcases List.mem_map.mp hmem with ⟨s, _, rfl⟩
        unfold ortho dot f1; simp only [K.mul_one]
        rw [← K.mul_assoc, K.mul_comm v.z (K.neg (K.add v.x (K.mul v.y s))),
            K.mul_assoc, K.mul_inv v.z hvz, K.mul_one, K.add_neg]
  · have hvz0 : v.z = K.zero := Classical.byContradiction hvz
    by_cases hvy : v.y ≠ K.zero
    · let f2 : F -> Pt F K := fun s =>
        { x := K.one, y := K.mul (K.neg v.x) (K.inv v.y), z := s,
          canon := Or.inl rfl }
      let w0 : Pt F K :=
        { x := K.zero, y := K.zero, z := K.one,
          canon := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩) }
      refine ⟨w0 :: K.elems.map f2, ?_, by simp, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · intro hmem; rcases List.mem_map.mp hmem with ⟨_, _, hs⟩
          exact K.one_ne_zero (congrArg Pt.x hs)
        · exact map_nodup_of_inj (fun _ _ h => congrArg Pt.z h) K.elems_nodup
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · unfold ortho dot w0; simp only [hvz0, K.mul_zero, K.zero_mul, K.zero_add]
        · rcases List.mem_map.mp hmem with ⟨s, _, rfl⟩
          unfold ortho dot f2; simp only [hvz0, K.mul_one, K.zero_mul, K.add_zero]
          rw [← K.mul_assoc, K.mul_comm v.y (K.neg v.x), K.mul_assoc, K.mul_inv v.y hvy,
              K.mul_one, K.add_neg]
    · have hvy0 : v.y = K.zero := Classical.byContradiction hvy
      let f3 : F -> Pt F K := fun s =>
        { x := K.zero, y := K.one, z := s,
          canon := Or.inr (Or.inl ⟨rfl, rfl⟩) }
      let w0 : Pt F K :=
        { x := K.zero, y := K.zero, z := K.one,
          canon := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩) }
      refine ⟨w0 :: K.elems.map f3, ?_, by simp, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · intro hmem; rcases List.mem_map.mp hmem with ⟨_, _, hs⟩
          exact K.one_ne_zero (congrArg Pt.y hs)
        · exact map_nodup_of_inj (fun _ _ h => congrArg Pt.z h) K.elems_nodup
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · unfold ortho dot w0; simp [hvz0, hvy0, K.mul_zero, K.zero_mul, K.add_zero]
        · rcases List.mem_map.mp hmem with ⟨s, _, rfl⟩
          unfold ortho dot f3; simp [hvz0, hvy0, K.mul_zero, K.zero_mul, K.add_zero]

theorem erGraph_deg_ge {F : Type} (K : FinField F) (v : Pt F K) :
    ∃ nbrs : List (Pt F K), nbrs.Nodup ∧ K.elems.length <= nbrs.length ∧
      ∀ w, w ∈ nbrs -> erAdj K v w := by
  classical
  rcases exists_ortho_pt_count K v with ⟨L, hnd, hlen, hortho⟩
  refine ⟨L.erase v, hnd.erase v, ?_, ?_⟩
  · by_cases hv : v ∈ L
    · have := List.length_erase_of_mem hv; omega
    · rw [List.erase_of_not_mem hv]; omega
  · intro w hw
    have hpair := hnd.mem_erase_iff.mp hw
    exact ⟨fun h => hpair.1 h.symm, hortho w hpair.2⟩

theorem polarity_lower_bound {F : Type} (K : FinField F) :
    (allPts K).length = K.elems.length * K.elems.length + K.elems.length + 1 ∧
    SimpleGraph_C4Free (erAdj K) ∧
    (∀ v : Pt F K, ∃ nbrs : List (Pt F K),
      nbrs.Nodup ∧ K.elems.length <= nbrs.length ∧ ∀ w, w ∈ nbrs -> erAdj K v w) :=
  ⟨length_allPts K, erGraph_isC4Free K, erGraph_deg_ge K⟩

/-! ### Section 3: Prime field `F_p` for every prime `p >= 2` -/

def IsPrime (p : Nat) : Prop :=
  2 <= p ∧ ∀ d, d ∣ p -> d = 1 ∨ d = p

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h2
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left h1 h)
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p a)

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hn : p ∣ (a * b).natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  rw [Int.natAbs_mul] at hn
  rcases prime_dvd_mul_nat hp hn with ha | hb
  · exact Or.inl (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ha))
  · exact Or.inr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hb))

theorem exists_inv_mod_prime {p : Nat} (hp : IsPrime p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    ∃ r : Int, (p : Int) ∣ a * r - 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  let f : Fin p -> Fin p := fun x =>
    ⟨((a * (x.val : Int)) % (p : Int)).toNat, by
      have h1 : 0 <= (a * (x.val : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
      have h2 : (a * (x.val : Int)) % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  have hsurj : ∀ y : Fin p, ∃ x : Fin p, f x = y := by
    intro y
    apply Classical.byContradiction
    intro hnone
    have hinj : ∀ x1 x2 : Fin p, f x1 = f x2 -> x1 = x2 := by
      intro x1 x2 heq
      have hmod : (a * (x1.val : Int)) % (p : Int) = (a * (x2.val : Int)) % (p : Int) := by
        have hv : ((f x1).val : Int) = ((f x2).val : Int) := by rw [heq]
        have h1 : 0 <= (a * (x1.val : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
        have h2 : 0 <= (a * (x2.val : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
        simp only [f] at hv
        rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hv
        exact hv
      have hdvd : (p : Int) ∣ a * ((x1.val : Int) - (x2.val : Int)) := by
        rw [Int.mul_sub]
        have hq1 := Int.mul_ediv_add_emod (a * (x1.val : Int)) (p : Int)
        have hq2 := Int.mul_ediv_add_emod (a * (x2.val : Int)) (p : Int)
        refine ⟨(a * (x1.val : Int)) / (p : Int) - (a * (x2.val : Int)) / (p : Int), ?_⟩
        rw [Int.mul_sub]; omega
      rcases prime_dvd_mul_int hp hdvd with h1 | h2
      · exact absurd h1 ha
      · rcases h2 with ⟨k, hk⟩
        have hlt1 := x1.isLt; have hlt2 := x2.isLt
        have hk0 : k = 0 := by
          by_cases hpos : 0 < k
          · have : (p : Int) * 1 <= (p : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            rw [Int.mul_one] at this; omega
          · by_cases hneg : k < 0
            · have : (p : Int) * 1 <= (p : Int) * (-k) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              rw [Int.mul_one, Int.mul_neg] at this; omega
            · omega
        rw [hk0, Int.mul_zero] at hk
        exact Fin.ext (by omega)
    have hnd : ((List.finRange p).map f).Nodup := map_nodup_of_inj hinj (List.nodup_finRange p)
    have hmiss : y ∉ (List.finRange p).map f := fun hmem => by
      rcases List.mem_map.mp hmem with ⟨x, _, hfx⟩; exact hnone ⟨x, hfx⟩
    have hlen_sub : ∀ (xs ys : List (Fin p)), xs.Nodup -> (∀ z, z ∈ xs -> z ∈ ys) -> xs.length <= ys.length := by
      intro xs
      induction xs with
      | nil => intro _ _ _; simp
      | cons x xs ih =>
        intro ys hnd hmem
        have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
        have hxm : x ∈ ys := hmem x (List.mem_cons_self ..)
        have hle := ih (ys.erase x) hxs (fun z hz => by
          have hzne : z ≠ x := fun h => hx (h ▸ hz)
          exact (List.mem_erase_of_ne hzne).mpr (hmem z (List.mem_cons_of_mem x hz)))
        have her := List.length_erase_of_mem hxm
        have hy_pos : 0 < ys.length := List.length_pos_of_mem hxm
        simp only [List.length_cons]; omega
    have hge := hlen_sub (y :: (List.finRange p).map f) (List.finRange p)
      (List.nodup_cons.mpr ⟨hmiss, hnd⟩) (fun z _ => List.mem_finRange z)
    simp only [List.length_cons, List.length_map, List.length_finRange] at hge
    omega
  rcases hsurj ⟨1, by have := hp.1; omega⟩ with ⟨r, hr⟩
  refine ⟨(r.val : Int), ?_⟩
  have hmod : (a * (r.val : Int)) % (p : Int) = 1 := by
    have hv : ((f r).val : Int) = 1 := by rw [hr]; rfl
    have h1 : 0 <= (a * (r.val : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
    simp only [f] at hv
    rw [Int.toNat_of_nonneg h1] at hv
    exact hv
  have hq := Int.mul_ediv_add_emod (a * (r.val : Int)) (p : Int)
  exact ⟨(a * (r.val : Int)) / (p : Int), by omega⟩

noncomputable def fpField {p : Nat} (hp : IsPrime p) : FinField (Fin p) :=
  have hp0 : 0 < p := by have := hp.1; omega
  have hp1 : 1 < p := by have := hp.1; omega
  { zero := ⟨0, hp0⟩
    one := ⟨1, hp1⟩
    add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ hp0⟩
    sub := fun a b => ⟨(a.val + p - b.val) % p, Nat.mod_lt _ hp0⟩
    neg := fun a => ⟨(p - a.val) % p, Nat.mod_lt _ hp0⟩
    mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ hp0⟩
    inv := fun a =>
      let _ : Decidable ((p : Int) ∣ (a.val : Int)) := Classical.propDecidable _
      if hd : (p : Int) ∣ (a.val : Int) then ⟨0, hp0⟩
      else
        let r := Classical.choose (exists_inv_mod_prime hp hd)
        ⟨(r % (p : Int)).toNat, by
          have h1 := Int.emod_nonneg r (by omega : (p : Int) ≠ 0)
          have h2 := Int.emod_lt_of_pos r (by omega : (0 : Int) < p)
          omega⟩
    elems := List.finRange p
    elems_nodup := List.nodup_finRange p
    mem_elems := List.mem_finRange
    one_ne_zero := fun h => by have := congrArg Fin.val h; simp at this
    add_comm := fun a b => Fin.ext (by simp [Nat.add_comm])
    add_assoc := fun a b c => Fin.ext (by simp [Nat.add_assoc])
    zero_add := fun a => Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
    add_zero := fun a => Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
    add_neg := fun a => Fin.ext <| by
      show (a.val + (p - a.val) % p) % p = 0
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]
    sub_eq_add_neg := fun a b => Fin.ext <| by
      show (a.val + p - b.val) % p = (a.val + (p - b.val) % p) % p
      rw [Nat.add_mod a.val ((p - b.val) % p), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_sub_assoc (Nat.le_of_lt b.isLt)]
    mul_comm := fun a b => Fin.ext (by simp [Nat.mul_comm])
    mul_assoc := fun a b c => Fin.ext (by
      show ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
    one_mul := fun a => Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
    mul_one := fun a => Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
    zero_mul := fun _ => Fin.ext (by simp)
    mul_zero := fun _ => Fin.ext (by simp)
    mul_add := fun a b c => Fin.ext (by
      show (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
      rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])
    add_mul := fun a b c => Fin.ext (by
      show (((a.val + b.val) % p) * c.val) % p = ((a.val * c.val) % p + (b.val * c.val) % p) % p
      rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])
    mul_inv := fun a ha => Fin.ext <| by
      have hd : ¬ (p : Int) ∣ (a.val : Int) := fun h => by
        have hn : p ∣ a.val := Int.natCast_dvd_natCast.mp h
        rcases hn with ⟨k, hk⟩
        cases k with
        | zero => exact ha (Fin.ext (by simpa using hk))
        | succ k =>
          have hle := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
          change p <= p * (k + 1) at hle
          change a.val = p * (k + 1) at hk
          have := a.isLt
          exact absurd hk (by omega)
      simp only [hd, dite_false]
      let r := Classical.choose (exists_inv_mod_prime hp hd)
      have hr : (p : Int) ∣ (a.val : Int) * r - 1 := Classical.choose_spec (exists_inv_mod_prime hp hd)
      have h1 : 0 <= r % (p : Int) := Int.emod_nonneg r (by omega)
      have hmod : (((a.val * (r % (p : Int)).toNat) % p : Nat) : Int) = 1 := by
        rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg h1]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        rcases hr with ⟨k, hk⟩
        have heq : (a.val : Int) * r = 1 + (p : Int) * k := by omega
        rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      exact Int.ofNat.inj hmod }

theorem fpField_char {p : Nat} (hp : IsPrime p) : (fpField hp).ofNat p = (fpField hp).zero := by
  have haux : ∀ n : Nat, ((fpField hp).ofNat n).val = n % p := by
    intro n
    induction n with
    | zero => simp [FinField.ofNat, fpField]
    | succ n ih =>
      show (((fpField hp).ofNat n).val + 1) % p = (n + 1) % p
      rw [ih, Nat.mod_add_mod]
  exact Fin.ext (by rw [haux, Nat.mod_self]; rfl)

theorem fpField_length {p : Nat} (hp : IsPrime p) : (fpField hp).elems.length = p := by
  simp [fpField, List.length_finRange]

/-! ### Section 4: Binomial theorem and Frobenius endomorphism in characteristic `p` -/

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  have hfact : ∀ n m : Nat, m <= n -> choose n m * (fact m * fact (n - m)) = fact n := by
    intro n
    induction n with
    | zero => intro m hm; cases Nat.eq_zero_of_le_zero hm; simp [choose, fact]
    | succ n ih =>
      intro m hm
      cases m with
      | zero => simp [choose, fact]
      | succ m =>
        by_cases hmeq : m = n
        · subst hmeq
          have : choose (m + 1) (m + 1) = 1 := by
            have h0 : ∀ t, choose t t = 1 := by
              intro t; induction t with
              | zero => rfl
              | succ t iht =>
                simp only [choose, iht]
                have hz : ∀ a b, a < b -> choose a b = 0 := by
                  intro a; induction a with
                  | zero => intro b hb; cases b with | zero => omega | succ b => rfl
                  | succ a iha =>
                    intro b hb; cases b with
                    | zero => omega
                    | succ b => simp [choose, iha b (by omega), iha (b + 1) (by omega)]
                rw [hz t (t + 1) (by omega), Nat.add_zero]
            exact h0 (m + 1)
          simp [this, fact]
        · have hmlt : m < n := by omega
          have h1 := ih m (Nat.le_of_lt hmlt)
          have h2 := ih (m + 1) hmlt
          simp only [choose, Nat.add_mul]
          have hs1 : n + 1 - (m + 1) = n - m := by omega
          rw [hs1]
          have hnm : n - m = (n - (m + 1)) + 1 := by omega
          have hf1 : choose n m * (fact (m + 1) * fact (n - m)) = (m + 1) * fact n := by
            calc choose n m * (fact (m + 1) * fact (n - m))
                = choose n m * (((m + 1) * fact m) * fact (n - m)) := rfl
              _ = (m + 1) * (choose n m * (fact m * fact (n - m))) := by
                  rw [Nat.mul_assoc (m + 1), ← Nat.mul_assoc (choose n m),
                      Nat.mul_comm (choose n m) (m + 1), Nat.mul_assoc]
              _ = (m + 1) * fact n := by rw [h1]
          have hf2 : choose n (m + 1) * (fact (m + 1) * fact (n - m)) = (n - m) * fact n := by
            calc choose n (m + 1) * (fact (m + 1) * fact (n - m))
                = choose n (m + 1) * (fact (m + 1) * ((n - m) * fact (n - (m + 1)))) := by
                    rw [hnm]; rfl
              _ = (n - m) * (choose n (m + 1) * (fact (m + 1) * fact (n - (m + 1)))) := by
                  rw [← Nat.mul_assoc (fact (m + 1)), Nat.mul_comm (fact (m + 1)) (n - m),
                      Nat.mul_assoc (n - m), ← Nat.mul_assoc (choose n (m + 1)),
                      Nat.mul_comm (choose n (m + 1)) (n - m), Nat.mul_assoc]
              _ = (n - m) * fact n := by rw [h2]
          rw [hf1, hf2, ← Nat.add_mul, show (m + 1) + (n - m) = n + 1 by omega]; rfl
  have hnot_dvd_fact : ∀ m : Nat, m < p -> ¬ p ∣ fact m := by
    intro m hm
    induction m with
    | zero =>
      intro ⟨k, hk⟩
      cases k with
      | zero => simp [fact] at hk
      | succ k =>
        have hle := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
        change p <= p * (k + 1) at hle
        have := hp.1
        change 1 = p * (k + 1) at hk
        omega
    | succ m ih =>
      intro hd
      rw [show fact (m + 1) = (m + 1) * fact m from rfl] at hd
      rcases prime_dvd_mul_nat hp hd with h1 | h2
      · rcases h1 with ⟨k, hk⟩
        cases k with
        | zero => omega
        | succ k =>
          have hle := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
          change p <= p * (k + 1) at hle
          change m + 1 = p * (k + 1) at hk
          omega
      · exact ih (by omega) h2
  have heq := hfact p k (Nat.le_of_lt hkp)
  have hp_dvd : p ∣ fact p := by
    cases p with
    | zero => have := hp.1; omega
    | succ p' => exact Nat.dvd_mul_right _ _
  rw [← heq] at hp_dvd
  rcases prime_dvd_mul_nat hp hp_dvd with hc | hf
  · exact hc
  · rcases prime_dvd_mul_nat hp hf with h1 | h2
    · exact absurd h1 (hnot_dvd_fact k hkp)
    · exact absurd h2 (hnot_dvd_fact (p - k) (by omega))

def sumN {F : Type} (K : FinField F) : Nat -> (Nat -> F) -> F
  | 0, _ => K.zero
  | n + 1, f => K.add (sumN K n f) (f n)

theorem sumN_add {F : Type} (K : FinField F) (n : Nat) (f g : Nat -> F) :
    sumN K n (fun k => K.add (f k) (g k)) = K.add (sumN K n f) (sumN K n g) := by
  induction n with
  | zero => simp [sumN, K.add_zero]
  | succ n ih =>
    simp only [sumN, ih]
    calc K.add (K.add (sumN K n f) (sumN K n g)) (K.add (f n) (g n))
        = K.add (sumN K n f) (K.add (sumN K n g) (K.add (f n) (g n))) := K.add_assoc ..
      _ = K.add (sumN K n f) (K.add (f n) (K.add (sumN K n g) (g n))) := by
          congr 1; rw [← K.add_assoc, K.add_comm (sumN K n g) (f n), K.add_assoc]
      _ = K.add (K.add (sumN K n f) (f n)) (K.add (sumN K n g) (g n)) := (K.add_assoc ..).symm

theorem sumN_mul_right {F : Type} (K : FinField F) (n : Nat) (f : Nat -> F) (c : F) :
    K.mul (sumN K n f) c = sumN K n (fun k => K.mul (f k) c) := by
  induction n with
  | zero => simp [sumN, K.zero_mul]
  | succ n ih => simp only [sumN, K.add_mul, ih]

theorem sumN_zero {F : Type} (K : FinField F) (n : Nat) (f : Nat -> F)
    (hf : ∀ k, k < n -> f k = K.zero) : sumN K n f = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN, ih (fun k hk => hf k (by omega)), hf n (by omega), K.add_zero]

theorem choose_self (n : Nat) : choose n n = 1 := by
  have hz : ∀ a b, a < b -> choose a b = 0 := by
    intro a; induction a with
    | zero => intro b hb; cases b with | zero => omega | succ b => rfl
    | succ a iha =>
      intro b hb; cases b with
      | zero => omega
      | succ b => simp [choose, iha b (by omega), iha (b + 1) (by omega)]
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, hz n (n + 1) (by omega)]

theorem choose_gt (a b : Nat) (h : a < b) : choose a b = 0 := by
  induction a generalizing b with
  | zero => cases b with | zero => omega | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => simp [choose, ih b (by omega), ih (b + 1) (by omega)]

theorem binom_pow {F : Type} (K : FinField F) (a b : F) (n : Nat) :
    K.pow (K.add a b) n =
      sumN K (n + 1) (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n - k)))) := by
  induction n with
  | zero => simp [FinField.pow, sumN, choose, FinField.ofNat, K.zero_add, K.one_mul]
  | succ n ih =>
    rw [K.pow_succ, ih, K.mul_add]
    rw [sumN_mul_right, sumN_mul_right]
    -- Split first sum (times a) into shifted index, second sum (times b) keeps index
    have hshift : sumN K (n + 1) (fun k => K.mul (K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n - k)))) a) =
                  sumN K (n + 1) (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a (k + 1)) (K.pow b (n - k)))) := by
      congr 1; funext k
      rw [K.mul_assoc, K.mul_assoc, K.mul_comm (K.pow b (n - k)) a, ← K.mul_assoc (K.pow a k) a]
      rfl
    have hkeep : sumN K (n + 1) (fun k => K.mul (K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n - k)))) b) =
                 sumN K (n + 1) (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k)))) := by
      have hgen : ∀ m, m <= n + 1 ->
          sumN K m (fun k => K.mul (K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n - k)))) b) =
          sumN K m (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k)))) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumN, ihm (by omega)]
          by_cases hmn : m <= n
          · have hs : n + 1 - m = (n - m) + 1 := by omega
            rw [hs, K.pow_succ, K.mul_assoc, K.mul_assoc]
          · have hch : choose n m = 0 := choose_gt n m (by omega)
            simp [hch, FinField.ofNat, K.zero_mul]
      exact hgen (n + 1) (Nat.le_refl _)
    rw [hshift, hkeep]
    -- Show S_a + S_b = sumN K (n + 2) (choose (n+1) k * a^k * b^{n+1-k})
    have hrec : ∀ m : Nat,
        K.add (sumN K m (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a (k + 1)) (K.pow b (n - k)))))
              (sumN K (m + 1) (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k))))) =
        sumN K (m + 1) (fun k => K.mul (K.ofNat (choose (n + 1) k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k)))) := by
      intro m
      induction m with
      | zero => simp [sumN, choose, K.zero_add]
      | succ m ihm =>
        rw [show sumN K (m + 1) (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a (k + 1)) (K.pow b (n - k)))) =
                K.add (sumN K m (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a (k + 1)) (K.pow b (n - k)))))
                      (K.mul (K.ofNat (choose n m)) (K.mul (K.pow a (m + 1)) (K.pow b (n - m)))) from rfl]
        rw [show sumN K (m + 2) (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k)))) =
                K.add (sumN K (m + 1) (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k)))))
                      (K.mul (K.ofNat (choose n (m + 1))) (K.mul (K.pow a (m + 1)) (K.pow b (n + 1 - (m + 1))))) from rfl]
        rw [show sumN K (m + 2) (fun k => K.mul (K.ofNat (choose (n + 1) k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k)))) =
                K.add (sumN K (m + 1) (fun k => K.mul (K.ofNat (choose (n + 1) k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k)))))
                      (K.mul (K.ofNat (choose (n + 1) (m + 1))) (K.mul (K.pow a (m + 1)) (K.pow b (n + 1 - (m + 1))))) from rfl]
        rw [← ihm]
        have hcomb :
            K.add (K.mul (K.ofNat (choose n m)) (K.mul (K.pow a (m + 1)) (K.pow b (n - m))))
                  (K.mul (K.ofNat (choose n (m + 1))) (K.mul (K.pow a (m + 1)) (K.pow b (n + 1 - (m + 1))))) =
            K.mul (K.ofNat (choose (n + 1) (m + 1))) (K.mul (K.pow a (m + 1)) (K.pow b (n + 1 - (m + 1)))) := by
          have hs : n + 1 - (m + 1) = n - m := by omega
          rw [hs, ← K.add_mul, ← K.ofNat_add]; rfl
        rw [← hcomb]
        calc K.add (K.add _ _) (K.add _ _)
            = K.add _ (K.add _ (K.add _ _)) := K.add_assoc ..
          _ = K.add _ (K.add _ (K.add _ _)) := by
              congr 1; rw [← K.add_assoc, K.add_comm (K.mul (K.ofNat (choose n m)) _), K.add_assoc]
          _ = K.add (K.add _ _) (K.add _ _) := (K.add_assoc ..).symm
    have hr := hrec (n + 1)
    have hlast : K.mul (K.ofNat (choose n (n + 1))) (K.mul (K.pow a (n + 1)) (K.pow b (n + 1 - (n + 1)))) = K.zero := by
      simp [choose_gt n (n + 1) (by omega), FinField.ofNat, K.zero_mul]
    rw [show sumN K (n + 2) (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k)))) =
            K.add (sumN K (n + 1) (fun k => K.mul (K.ofNat (choose n k)) (K.mul (K.pow a k) (K.pow b (n + 1 - k)))))
                  (K.mul (K.ofNat (choose n (n + 1))) (K.mul (K.pow a (n + 1)) (K.pow b (n + 1 - (n + 1))))) from rfl,
        hlast, K.add_zero] at hr
    exact hr

/-- Frobenius endomorphism in characteristic `p`: `(a + b)^p = a^p + b^p`. -/
theorem frob_add {F : Type} (K : FinField F) {p : Nat} (hp : IsPrime p)
    (hchar : K.ofNat p = K.zero) (a b : F) :
    K.pow (K.add a b) p = K.add (K.pow a p) (K.pow b p) := by
  have h0 : 0 < p := by have := hp.1; omega
  rw [binom_pow]
  rw [show sumN K (p + 1) (fun k => K.mul (K.ofNat (choose p k)) (K.mul (K.pow a k) (K.pow b (p - k)))) =
          K.add (sumN K p (fun k => K.mul (K.ofNat (choose p k)) (K.mul (K.pow a k) (K.pow b (p - k)))))
                (K.mul (K.ofNat (choose p p)) (K.mul (K.pow a p) (K.pow b (p - p)))) from rfl]
  have hpp : K.mul (K.ofNat (choose p p)) (K.mul (K.pow a p) (K.pow b (p - p))) = K.pow a p := by
    simp [choose_self, FinField.ofNat, K.zero_add, K.one_mul, K.mul_one, FinField.pow]
  rw [hpp]
  have hmid : sumN K p (fun k => K.mul (K.ofNat (choose p k)) (K.mul (K.pow a k) (K.pow b (p - k)))) = K.pow b p := by
    cases p with
    | zero => omega
    | succ p' =>
      have hsub : ∀ m, m <= p' ->
          sumN K (m + 1) (fun k => K.mul (K.ofNat (choose (p' + 1) k)) (K.mul (K.pow a k) (K.pow b (p' + 1 - k)))) =
          K.pow b (p' + 1) := by
        intro m hm
        induction m with
        | zero => simp [sumN, choose, FinField.ofNat, K.zero_add, K.one_mul, FinField.pow]
        | succ m ihm =>
          rw [show sumN K (m + 2) (fun k => K.mul (K.ofNat (choose (p' + 1) k)) (K.mul (K.pow a k) (K.pow b (p' + 1 - k)))) =
                  K.add (sumN K (m + 1) (fun k => K.mul (K.ofNat (choose (p' + 1) k)) (K.mul (K.pow a k) (K.pow b (p' + 1 - k)))))
                        (K.mul (K.ofNat (choose (p' + 1) (m + 1))) (K.mul (K.pow a (m + 1)) (K.pow b (p' + 1 - (m + 1))))) from rfl]
          have hdvd := prime_dvd_choose hp (k := m + 1) (by omega) (by omega)
          rcases hdvd with ⟨q, hq⟩
          rw [hq, K.ofNat_mul, hchar, K.zero_mul, K.zero_mul, K.add_zero]
          exact ihm (by omega)
      exact hsub p' (Nat.le_refl _)
  rw [hmid, K.add_comm]

theorem frob_pow_add {F : Type} (K : FinField F) {p : Nat} (hp : IsPrime p)
    (hchar : K.ofNat p = K.zero) (r : Nat) (a b : F) :
    K.pow (K.add a b) (p ^ r) = K.add (K.pow a (p ^ r)) (K.pow b (p ^ r)) := by
  induction r with
  | zero => simp [FinField.pow, K.one_mul]
  | succ r ih =>
    rw [Nat.pow_succ, K.pow_mul, ih, frob_add K hp hchar, ← K.pow_mul, ← K.pow_mul]

/-! ### Section 5: Polynomials over an arbitrary `FinField K` -/

namespace Poly

variable {F : Type} (K : FinField F)

/-- Remove trailing zeros from a little-endian polynomial coefficient list. -/
noncomputable def trim : List F -> List F
  | [] => []
  | a :: as =>
    let rest := trim as
    let _ : Decidable (a = K.zero) := Classical.propDecidable _
    match rest with
    | [] => if a = K.zero then [] else [a]
    | _ => a :: rest

/-- Coefficient at index `i` (returns `K.zero` out of bounds). -/
def coeff : List F -> Nat -> F
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: as, i + 1 => coeff as i

/-- Degree+1 length (`0` for zero polynomial, `deg + 1` for nonzero). -/
noncomputable def normLen (p : List F) : Nat := (trim K p).length

/-- Leading coefficient (`K.zero` for zero polynomial). -/
noncomputable def lead (p : List F) : F :=
  match (trim K p).reverse with
  | [] => K.zero
  | a :: _ => a

/-- Zero polynomial check. -/
noncomputable def isZero (p : List F) : Prop := trim K p = []

/-- Addition of polynomials (little-endian lists). -/
def add : List F -> List F -> List F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => K.add a b :: add p q

/-- Negation of a polynomial. -/
def neg (p : List F) : List F := p.map K.neg

/-- Subtraction of polynomials. -/
def sub (p q : List F) : List F := add K p (neg K q)

/-- Scalar multiplication. -/
def scale (c : F) (p : List F) : List F := p.map (K.mul c)

/-- Multiplication by `X^k` (prepend `k` zeros). -/
def shift : Nat -> List F -> List F
  | 0, p => p
  | k + 1, p => K.zero :: shift k p

/-- Polynomial multiplication. -/
def mul : List F -> List F -> List F
  | [], _ => []
  | a :: p, q => add K (scale K a q) (K.zero :: mul p q)

/-- Constant polynomial. -/
def const (c : F) : List F := [c]

/-- Indeterminate `X`. -/
def X : List F := [K.zero, K.one]

/-- Polynomial power. -/
def pow (p : List F) : Nat -> List F
  | 0 => [K.one]
  | n + 1 => mul K (pow p n) p

/-- Evaluation using Horner's rule. -/
def eval : List F -> F -> F
  | [], _ => K.zero
  | a :: p, x => K.add a (K.mul x (eval p x))

/-- Formal derivative (shifted index multiplier). -/
def derivAux : Nat -> List F -> List F
  | _, [] => []
  | n, a :: p => K.mul (K.ofNat n) a :: derivAux (n + 1) p

def deriv (p : List F) : List F :=
  match p with
  | [] => []
  | _ :: p' => derivAux K 1 p'

/-- Basic `trim` and `coeff` lemmas. -/
theorem coeff_trim (p : List F) (i : Nat) : coeff K (trim K p) i = coeff K p i := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    cases h : trim K p with
    | nil =>
      by_cases ha : a = K.zero
      · simp only [ha, ite_true]
        cases i with
        | zero => rfl
        | succ i =>
          have := ih i; rw [h] at this; exact this
      · simp only [ha, ite_false]
        cases i with
        | zero => rfl
        | succ i =>
          have := ih i; rw [h] at this; exact this
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i =>
        have := ih i; rw [h] at this; exact this

theorem trim_eq_of_coeff_eq {p q : List F} (h : ∀ i, coeff K p i = coeff K q i) :
    trim K p = trim K q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b q ihq =>
      have hb : b = K.zero := (h 0).symm
      have hq : trim K q = [] := (ihq (fun i => h (i + 1))).symm
      simp [trim, hq, hb]
  | cons a p ih =>
    cases q with
    | nil =>
      have ha : a = K.zero := h 0
      have hp : trim K p = [] := ih (q := []) (fun i => h (i + 1))
      simp [trim, hp, ha]
    | cons b q =>
      have hab : a = b := h 0
      have hpq : trim K p = trim K q := ih (fun i => h (i + 1))
      subst hab; simp [trim, hpq]

theorem trim_idem (p : List F) : trim K (trim K p) = trim K p :=
  trim_eq_of_coeff_eq K (coeff_trim K p)

theorem coeff_add (p q : List F) (i : Nat) :
    coeff K (add K p q) i = K.add (coeff K p i) (coeff K q i) := by
  induction p generalizing q i with
  | nil => simp [add, coeff, K.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [add, coeff, K.add_zero]
    | cons b q =>
      cases i with
      | zero => rfl
      | succ i => exact ih q i

theorem coeff_neg (p : List F) (i : Nat) : coeff K (neg K p) i = K.neg (coeff K p i) := by
  induction p generalizing i with
  | nil => simp [neg, coeff, K.neg_zero]
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem coeff_sub (p q : List F) (i : Nat) :
    coeff K (sub K p q) i = K.sub (coeff K p i) (coeff K q i) := by
  unfold sub
  rw [coeff_add, coeff_neg, K.sub_eq_add_neg]

theorem coeff_scale (c : F) (p : List F) (i : Nat) :
    coeff K (scale K c p) i = K.mul c (coeff K p i) := by
  induction p generalizing i with
  | nil => simp [scale, coeff, K.mul_zero]
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem eval_trim (p : List F) (x : F) : eval K (trim K p) x = eval K p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    cases h : trim K p with
    | nil =>
      rw [h] at ih
      by_cases ha : a = K.zero
      · simp [ha, eval, ← ih, K.mul_zero, K.add_zero]
      · simp [ha, eval, ← ih, K.mul_zero, K.add_zero]
    | cons b bs =>
      rw [h] at ih
      simp only [eval]
      rw [← ih]; rfl

theorem eval_add (p q : List F) (x : F) :
    eval K (add K p q) x = K.add (eval K p x) (eval K q x) := by
  induction p generalizing q with
  | nil => simp [add, eval, K.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [add, eval, K.add_zero]
    | cons b q =>
      simp only [add, eval, ih, K.mul_add]
      calc K.add (K.add a b) (K.add (K.mul x (eval K p x)) (K.mul x (eval K q x)))
          = K.add a (K.add b (K.add (K.mul x (eval K p x)) (K.mul x (eval K q x)))) := K.add_assoc ..
        _ = K.add a (K.add (K.mul x (eval K p x)) (K.add b (K.mul x (eval K q x)))) := by
            congr 1; rw [← K.add_assoc, K.add_comm b (K.mul x (eval K p x)), K.add_assoc]
        _ = K.add (K.add a (K.mul x (eval K p x))) (K.add b (K.mul x (eval K q x))) := (K.add_assoc ..).symm

theorem eval_neg (p : List F) (x : F) : eval K (neg K p) x = K.neg (eval K p x) := by
  induction p with
  | nil => simp [neg, eval, K.neg_zero]
  | cons a p ih =>
    change K.add (K.neg a) (K.mul x (eval K (neg K p) x)) = K.neg (K.add a (K.mul x (eval K p x)))
    rw [ih, K.mul_neg]
    apply K.add_right_cancel (c := K.add a (K.mul x (eval K p x)))
    rw [K.neg_add_cancel]
    calc K.add (K.add (K.neg a) (K.neg (K.mul x (eval K p x)))) (K.add a (K.mul x (eval K p x)))
        = K.add (K.neg a) (K.add (K.neg (K.mul x (eval K p x))) (K.add a (K.mul x (eval K p x)))) := K.add_assoc ..
      _ = K.add (K.neg a) (K.add a (K.add (K.neg (K.mul x (eval K p x))) (K.mul x (eval K p x)))) := by
          congr 1; rw [← K.add_assoc, K.add_comm (K.neg _) a, K.add_assoc]
      _ = K.add (K.neg a) (K.add a K.zero) := by rw [K.neg_add_cancel]
      _ = K.zero := by rw [K.add_zero, K.neg_add_cancel]

theorem eval_sub (p q : List F) (x : F) :
    eval K (sub K p q) x = K.sub (eval K p x) (eval K q x) := by
  unfold sub; rw [eval_add, eval_neg, K.sub_eq_add_neg]

theorem eval_scale (c : F) (p : List F) (x : F) :
    eval K (scale K c p) x = K.mul c (eval K p x) := by
  induction p with
  | nil => simp [scale, eval, K.mul_zero]
  | cons a p ih =>
    change K.add (K.mul c a) (K.mul x (eval K (scale K c p) x)) = K.mul c (K.add a (K.mul x (eval K p x)))
    rw [ih, K.mul_add]
    congr 1
    rw [← K.mul_assoc, K.mul_comm x c, K.mul_assoc]

theorem eval_mul (p q : List F) (x : F) :
    eval K (mul K p q) x = K.mul (eval K p x) (eval K q x) := by
  induction p with
  | nil => simp [mul, eval, K.zero_mul]
  | cons a p ih =>
    simp only [mul, eval_add, eval_scale, eval, K.zero_add, ih, K.add_mul]
    congr 1
    rw [← K.mul_assoc]

theorem eval_const (c x : F) : eval K (const c) x = c := by
  simp [const, eval, K.mul_zero, K.add_zero]

theorem eval_X (x : F) : eval K (X K) x = x := by
  simp [X, eval, K.zero_add, K.mul_zero, K.add_zero, K.mul_one]

theorem eval_pow (p : List F) (n : Nat) (x : F) :
    eval K (pow K p n) x = K.pow (eval K p x) n := by
  induction n with
  | zero => simp [pow, eval, FinField.pow, K.mul_zero, K.add_zero]
  | succ n ih => simp [pow, eval_mul, ih, FinField.pow]

theorem eval_shift (k : Nat) (p : List F) (x : F) :
    eval K (shift K k p) x = K.mul (K.pow x k) (eval K p x) := by
  induction k with
  | zero => simp [shift, FinField.pow, K.one_mul]
  | succ k ih =>
    simp only [shift, eval, K.zero_add, ih, FinField.pow]
    rw [← K.mul_assoc, K.mul_comm x (K.pow x k)]

theorem coeff_eq_zero_of_ge_trim {p : List F} {i : Nat} (hi : (trim K p).length <= i) :
    coeff K p i = K.zero := by
  rw [← coeff_trim K p i]
  have haux : ∀ (l : List F) (j : Nat), l.length <= j -> coeff K l j = K.zero := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro j hj
      cases j with
      | zero => simp at hj
      | succ j => exact ih j (by simp at hj; omega)
  exact haux (trim K p) i hi

theorem trim_cons_lead_ne_zero {p : List F} (hp : trim K p ≠ []) :
    lead K p ≠ K.zero := by
  have haux : ∀ (l : List F), trim K l ≠ [] ->
      match (trim K l).reverse with
      | [] => False
      | a :: _ => a ≠ K.zero := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a l ih =>
      intro hne
      simp only [trim] at hne ⊢
      cases hl : trim K l with
      | nil =>
        by_cases ha : a = K.zero
        · rw [hl] at hne; simp [ha] at hne
        · simp only [ha, ite_false, List.reverse_singleton]
          exact ha
      | cons b bs =>
        have ih' := ih (by rw [hl]; intro h; cases h)
        rw [hl] at ih'
        simp only [List.reverse_cons]
        cases hr : (b :: bs).reverse with
        | nil => rw [hr] at ih'; exact ih'.elim
        | cons c cs =>
          rw [hr] at ih'
          have hcons : bs.reverse ++ [b] ++ [a] = c :: (cs ++ [a]) := by
            rw [← List.reverse_cons, hr]; rfl
          rw [hcons]; exact ih'
  have h := haux p hp
  unfold lead
  cases hr : (trim K p).reverse with
  | nil => rw [hr] at h; exact h.elim
  | cons a _ => rw [hr] at h; exact h

theorem lead_eq_coeff_last {p : List F} (hp : trim K p ≠ []) :
    lead K p = coeff K p ((trim K p).length - 1) := by
  rw [← coeff_trim K p]
  unfold lead
  have haux : ∀ (l : List F), l ≠ [] ->
      match l.reverse with
      | [] => True
      | a :: _ => a = coeff K l (l.length - 1) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a l ih =>
      intro _
      cases l with
      | nil => simp [coeff]
      | cons b bs =>
        have ih' := ih (by intro h; cases h)
        simp only [List.reverse_cons]
        cases hr : (b :: bs).reverse with
        | nil =>
          have : (b :: bs).reverse.length = 0 := by rw [hr]; rfl
          simp at this
        | cons c cs =>
          rw [hr] at ih'
          have hcons : bs.reverse ++ [b] ++ [a] = c :: (cs ++ [a]) := by
            rw [← List.reverse_cons, hr]; rfl
          rw [hcons]
          simpa [coeff] using ih'
  have h := haux (trim K p) hp
  cases hr : (trim K p).reverse with
  | nil =>
    have : (trim K p).reverse.length = 0 := by rw [hr]; rfl
    simp at this; exact absurd this hp
  | cons a _ => rw [hr] at h; exact h

theorem trim_len_add_le (p q : List F) :
    (trim K (add K p q)).length <= max (trim K p).length (trim K q).length := by
  apply Classical.byContradiction; intro hlt
  have hgt : max (trim K p).length (trim K q).length < (trim K (add K p q)).length := by omega
  have hne : trim K (add K p q) ≠ [] := by
    intro h; rw [h] at hgt; simp at hgt
  have hlead := trim_cons_lead_ne_zero K hne
  rw [lead_eq_coeff_last K hne, coeff_add] at hlead
  have hidx_p : (trim K p).length <= (trim K (add K p q)).length - 1 := by omega
  have hidx_q : (trim K q).length <= (trim K (add K p q)).length - 1 := by omega
  rw [coeff_eq_zero_of_ge_trim K hidx_p, coeff_eq_zero_of_ge_trim K hidx_q, K.add_zero] at hlead
  exact hlead rfl

theorem trim_len_scale_le (c : F) (p : List F) :
    (trim K (scale K c p)).length <= (trim K p).length := by
  apply Classical.byContradiction; intro hlt
  have hgt : (trim K p).length < (trim K (scale K c p)).length := by omega
  have hne : trim K (scale K c p) ≠ [] := fun h => by rw [h] at hgt; simp at hgt
  have hlead := trim_cons_lead_ne_zero K hne
  rw [lead_eq_coeff_last K hne, coeff_scale, coeff_eq_zero_of_ge_trim K (by omega), K.mul_zero] at hlead
  exact hlead rfl

theorem trim_len_sub_le (p q : List F) :
    (trim K (sub K p q)).length <= max (trim K p).length (trim K q).length := by
  unfold sub
  have hneg : (trim K (neg K q)).length <= (trim K q).length := by
    apply Classical.byContradiction; intro hlt
    have hgt : (trim K q).length < (trim K (neg K q)).length := by omega
    have hne : trim K (neg K q) ≠ [] := fun h => by rw [h] at hgt; simp at hgt
    have hlead := trim_cons_lead_ne_zero K hne
    rw [lead_eq_coeff_last K hne, coeff_neg, coeff_eq_zero_of_ge_trim K (by omega), K.neg_zero] at hlead
    exact hlead rfl
  have := trim_len_add_le K p (neg K q)
  omega

theorem trim_len_shift_le (k : Nat) (p : List F) :
    (trim K (shift K k p)).length <= k + (trim K p).length := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    simp only [shift, trim]
    cases h : trim K (shift K k p) with
    | nil => simp
    | cons b bs =>
      rw [h] at ih
      simp only [List.length_cons] at ih ⊢
      omega

theorem coeff_shift (k : Nat) (p : List F) (i : Nat) :
    coeff K (shift K k p) i = if i < k then K.zero else coeff K p (i - k) := by
  induction k generalizing i with
  | zero => simp [shift]
  | succ k ih =>
    cases i with
    | zero => simp [shift, coeff]
    | succ i =>
      simp only [shift, coeff, ih, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]

/-- Single reduction step of polynomial long division of `a` by nonzero `b`. -/
noncomputable def divModFuel (b : List F) : Nat -> List F -> List F × List F
  | 0, a => ([], trim K a)
  | fuel + 1, a =>
    let ta := trim K a
    let tb := trim K b
    if ta.length < tb.length then ([], ta)
    else if tb.length = 0 then ([], ta)
    else
      let k := ta.length - tb.length
      let c := K.mul (lead K ta) (K.inv (lead K tb))
      let term := shift K k [c]
      let a' := trim K (sub K ta (scale K c (shift K k tb)))
      let (q, r) := divModFuel b fuel a'
      (trim K (add K term q), r)

noncomputable def divMod (a b : List F) : List F × List F :=
  divModFuel K b (trim K a).length a

theorem divModFuel_spec (b : List F) (hb : trim K b ≠ []) (fuel : Nat) (a : List F)
    (hf : (trim K a).length <= fuel) :
    let (q, r) := divModFuel K b fuel a
    (trim K r).length < (trim K b).length ∧
    ∀ i, coeff K a i = coeff K (add K (mul K q b) r) i := by
  induction fuel generalizing a with
  | zero =>
    have ha0 : (trim K a).length = 0 := by omega
    have htb_pos : 0 < (trim K b).length := by
      cases h : trim K b with
      | nil => exact absurd h hb
      | cons _ _ => simp
    simp only [divModFuel]
    refine ⟨by rw [trim_idem]; omega, fun i => ?_⟩
    simp [mul, add, coeff_trim]
  | succ fuel ih =>
    simp only [divModFuel]
    by_cases hlt : (trim K a).length < (trim K b).length
    · simp only [hlt, ite_true]
      refine ⟨by rw [trim_idem]; exact hlt, fun i => ?_⟩
      simp [mul, add, coeff_trim]
    · have hge : (trim K b).length <= (trim K a).length := by omega
      have htb_pos : 0 < (trim K b).length := by
        cases h : trim K b with
        | nil => exact absurd h hb
        | cons _ _ => simp
      have htb_ne0 : (trim K b).length ≠ 0 := by omega
      simp only [hlt, ite_false, htb_ne0]
      let ta := trim K a
      let tb := trim K b
      let k := ta.length - tb.length
      let c := K.mul (lead K ta) (K.inv (lead K tb))
      let a' := trim K (sub K ta (scale K c (shift K k tb)))
      have hta_len : ta.length = (trim K a).length := rfl
      have htb_len : tb.length = (trim K b).length := rfl
      have hk_def : k = ta.length - tb.length := rfl
      have ha'_lt : a'.length < ta.length := by
        -- Leading coefficient cancels!
        have hle1 : a'.length <= ta.length := by
          have hsub := trim_len_sub_le K ta (scale K c (shift K k tb))
          have hsc := trim_len_scale_le K c (shift K k tb)
          have hsh := trim_len_shift_le K k tb
          have hta_id : (trim K ta).length = ta.length := by simp [ta, trim_idem]
          have htb_id : (trim K tb).length = tb.length := by simp [tb, trim_idem]
          have hlen_a' : a'.length = (trim K (sub K ta (scale K c (shift K k tb)))).length := rfl
          have hk_eq : k + tb.length = ta.length := by omega
          omega
        by_cases heq : a'.length = ta.length
        · have ha'_ne : trim K a' ≠ [] := by
            rw [trim_idem]; intro h; have : a'.length = 0 := by rw [show a' = trim K (sub K ta (scale K c (shift K k tb))) from rfl, h]; rfl
            omega
          have hlead := trim_cons_lead_ne_zero K ha'_ne
          rw [lead_eq_coeff_last K ha'_ne, show (trim K a').length = ta.length by rw [trim_idem]; exact heq] at hlead
          have hlast_zero : coeff K a' (ta.length - 1) = K.zero := by
            change coeff K (trim K (sub K ta (scale K c (shift K k tb)))) (ta.length - 1) = K.zero
            rw [coeff_trim, coeff_sub, coeff_scale, coeff_shift]
            have hge_k : ¬ (ta.length - 1 < k) := by omega
            simp only [hge_k, ite_false]
            have hidx : ta.length - 1 - k = tb.length - 1 := by omega
            rw [hidx]
            have hta_ne : trim K ta ≠ [] := by
              rw [trim_idem]; intro h; have : ta.length = 0 := by rw [show ta = trim K a from rfl, h]; rfl
              omega
            have htb_ne : trim K tb ≠ [] := by
              rw [trim_idem]; exact hb
            have hla : coeff K ta (ta.length - 1) = lead K ta := by
              have := lead_eq_coeff_last K hta_ne; rw [trim_idem] at this; exact this.symm
            have hlb : coeff K tb (tb.length - 1) = lead K tb := by
              have := lead_eq_coeff_last K htb_ne; rw [trim_idem] at this; exact this.symm
            rw [hla, hlb]
            have hlb_nz : lead K tb ≠ K.zero := by
              have := trim_cons_lead_ne_zero K htb_ne; simpa [tb] using this
            have hmul_c : K.mul c (lead K tb) = lead K ta := by
              show K.mul (K.mul (lead K ta) (K.inv (lead K tb))) (lead K tb) = lead K ta
              rw [K.mul_assoc, K.inv_mul hlb_nz, K.mul_one]
            rw [hmul_c, K.sub_eq_zero_of_eq rfl]
          exact absurd hlast_zero hlead
        · omega
      have ih_spec := ih a' (by rw [trim_idem]; change a'.length <= fuel; omega)
      rcases hdm : divModFuel K b fuel a' with ⟨q, r⟩
      rw [hdm] at ih_spec
      refine ⟨ih_spec.1, fun i => ?_⟩
      -- Show coeff(a, i) = coeff(add(mul(trim(add(shift k [c], q)), b), r), i)
      have hmul_term : ∀ j, coeff K (mul K (shift K k [c]) b) j = coeff K (scale K c (shift K k tb)) j := by
        intro j
        have hm : ∀ m (p : List F) j', coeff K (mul K (shift K m [c]) p) j' =
                  coeff K (scale K c (shift K m p)) j' := by
          intro m p
          induction m with
          | zero =>
            intro j'
            simp only [shift, mul]
            rw [coeff_add, coeff_scale]
            cases j' with
            | zero => simp [coeff, K.add_zero]
            | succ j' => simp [coeff, K.add_zero]
          | succ m ihm =>
            intro j'
            change coeff K (add K (scale K K.zero p) (K.zero :: mul K (shift K m [c]) p)) j' =
                   coeff K (scale K c (K.zero :: shift K m p)) j'
            rw [coeff_add, coeff_scale]
            cases j' with
            | zero => simp [coeff, scale, K.zero_mul, K.zero_add, K.mul_zero]
            | succ j' =>
              have := ihm j'
              simp only [coeff, scale, List.map_cons, K.zero_mul, K.zero_add] at this ⊢
              exact this
        have := hm k b j
        rw [show coeff K (scale K c (shift K k tb)) j = coeff K (scale K c (shift K k b)) j by
          rw [coeff_scale, coeff_scale, coeff_shift, coeff_shift]
          by_cases hjk : j < k
          · simp [hjk]
          · simp [hjk, tb, coeff_trim]]
        exact this
      have hadd_mul : ∀ (p1 p2 p3 : List F) j,
          coeff K (mul K (add K p1 p2) p3) j =
          K.add (coeff K (mul K p1 p3) j) (coeff K (mul K p2 p3) j) := by
        intro p1
        induction p1 with
        | nil => intro p2 p3 j; simp [add, mul, coeff, K.zero_add]
        | cons x p1 ihp =>
          intro p2 p3 j
          cases p2 with
          | nil => simp [add, mul, coeff, K.add_zero]
          | cons y p2 =>
            simp only [add, mul, coeff_add, coeff_scale, K.add_mul]
            cases j with
            | zero => simp [coeff, K.add_zero]
            | succ j =>
              simp only [coeff, ihp p2 p3 j]
              calc K.add (K.add (K.mul x (coeff K p3 (j + 1))) (K.mul y (coeff K p3 (j + 1))))
                         (K.add (coeff K (mul K p1 p3) j) (coeff K (mul K p2 p3) j))
                  = K.add (K.mul x (coeff K p3 (j + 1)))
                          (K.add (K.mul y (coeff K p3 (j + 1)))
                                 (K.add (coeff K (mul K p1 p3) j) (coeff K (mul K p2 p3) j))) := K.add_assoc ..
                _ = K.add (K.mul x (coeff K p3 (j + 1)))
                          (K.add (coeff K (mul K p1 p3) j)
                                 (K.add (K.mul y (coeff K p3 (j + 1))) (coeff K (mul K p2 p3) j))) := by
                    congr 1; rw [← K.add_assoc, K.add_comm (K.mul y _), K.add_assoc]
                _ = K.add (K.add (K.mul x (coeff K p3 (j + 1))) (coeff K (mul K p1 p3) j))
                          (K.add (K.mul y (coeff K p3 (j + 1))) (coeff K (mul K p2 p3) j)) := (K.add_assoc ..).symm
      have hmul_trim_left : ∀ (p1 p2 : List F) j, coeff K (mul K (trim K p1) p2) j = coeff K (mul K p1 p2) j := by
        intro p1
        induction p1 with
        | nil => intro _ _; rfl
        | cons x p1 ihp =>
          intro p2 j
          simp only [trim]
          cases h : trim K p1 with
          | nil =>
            have h0 : ∀ j', coeff K (mul K p1 p2) j' = K.zero := fun j' => by
              have := ihp p2 j'; rw [h] at this; simpa [mul, coeff] using this.symm
            by_cases hx : x = K.zero
            · simp only [hx, ite_true, mul, coeff_add, coeff_scale, K.zero_mul, K.zero_add]
              cases j with
              | zero => rfl
              | succ j => exact (h0 j).symm
            · simp only [hx, ite_false, mul, coeff_add, coeff_scale]
              cases j with
              | zero => simp [coeff]
              | succ j => simp [coeff, h0 j]
          | cons y ys =>
            simp only [mul, coeff_add, coeff_scale]
            cases j with
            | zero => rfl
            | succ j =>
              have := ihp p2 j; rw [h] at this; simp only [coeff] at this ⊢
              change K.add (K.mul x (coeff K p2 (j + 1))) (coeff K (mul K (y :: ys) p2) j) = _
              rw [this]
      rw [coeff_add, hmul_trim_left, hadd_mul, hmul_term]
      have ha'_eq := ih_spec.2 i
      rw [coeff_trim, coeff_sub, coeff_add] at ha'_eq
      rw [← coeff_trim K a i]
      show coeff K ta i = _
      calc coeff K ta i
          = K.add (K.sub (coeff K ta i) (coeff K (scale K c (shift K k tb)) i))
                  (coeff K (scale K c (shift K k tb)) i) := (K.add_sub_cancel _ _).symm
        _ = K.add (K.add (coeff K (mul K q b) i) (coeff K r i))
                  (coeff K (scale K c (shift K k tb)) i) := by rw [ha'_eq]
        _ = K.add (K.add (coeff K (scale K c (shift K k tb)) i) (coeff K (mul K q b) i))
                  (coeff K r i) := by
            rw [K.add_comm (K.add (coeff K (mul K q b) i) (coeff K r i)), ← K.add_assoc]

end Poly

/-! ### Section 6: Polynomial ring laws, Bezout, irreducibles, and `K[X]/(f)` -/

namespace Poly

variable {F : Type} (K : FinField F)

def pEq (p q : List F) : Prop := ∀ i, coeff K p i = coeff K q i

def dvd (a b : List F) : Prop := ∃ q, pEq K b (mul K q a)

def Irred (f : List F) : Prop :=
  2 <= (trim K f).length ∧
  ∀ a b, pEq K f (mul K a b) -> (trim K a).length <= 1 ∨ (trim K b).length <= 1

theorem pEq_refl (p : List F) : pEq K p p := fun _ => rfl
theorem pEq_symm {p q : List F} (h : pEq K p q) : pEq K q p := fun i => (h i).symm
theorem pEq_trans {p q r : List F} (h1 : pEq K p q) (h2 : pEq K q r) : pEq K p r :=
  fun i => (h1 i).trans (h2 i)

theorem pEq_iff_trim_eq {p q : List F} : pEq K p q ↔ trim K p = trim K q :=
  ⟨trim_eq_of_coeff_eq K, fun h i => by rw [← coeff_trim K p i, ← coeff_trim K q i, h]⟩

theorem pEq_trim (p : List F) : pEq K (trim K p) p := fun i => coeff_trim K p i

theorem add_comm (p q : List F) : pEq K (add K p q) (add K q p) := fun i => by
  rw [coeff_add, coeff_add, K.add_comm]

theorem add_assoc (p q r : List F) : pEq K (add K (add K p q) r) (add K p (add K q r)) := fun i => by
  rw [coeff_add, coeff_add, coeff_add, coeff_add, K.add_assoc]

theorem add_zero (p : List F) : pEq K (add K p []) p := fun i => by
  rw [coeff_add]; show K.add (coeff K p i) K.zero = coeff K p i; exact K.add_zero _

theorem zero_add (p : List F) : pEq K (add K [] p) p := fun i => by
  rw [coeff_add]; show K.add K.zero (coeff K p i) = coeff K p i; exact K.zero_add _

theorem add_neg (p : List F) : pEq K (add K p (neg K p)) [] := fun i => by
  rw [coeff_add, coeff_neg, K.add_neg]; rfl

theorem add_congr {p1 p2 q1 q2 : List F} (hp : pEq K p1 p2) (hq : pEq K q1 q2) :
    pEq K (add K p1 q1) (add K p2 q2) := fun i => by
  rw [coeff_add, coeff_add, hp i, hq i]

theorem neg_congr {p q : List F} (h : pEq K p q) : pEq K (neg K p) (neg K q) := fun i => by
  rw [coeff_neg, coeff_neg, h i]

theorem sub_congr {p1 p2 q1 q2 : List F} (hp : pEq K p1 p2) (hq : pEq K q1 q2) :
    pEq K (sub K p1 q1) (sub K p2 q2) :=
  add_congr K hp (neg_congr K hq)

theorem scale_add (c : F) (p q : List F) :
    pEq K (scale K c (add K p q)) (add K (scale K c p) (scale K c q)) := fun i => by
  rw [coeff_scale, coeff_add, coeff_add, coeff_scale, coeff_scale, K.mul_add]

theorem scale_mul_left (c : F) (p q : List F) :
    pEq K (mul K (scale K c p) q) (scale K c (mul K p q)) := by
  induction p with
  | nil => intro i; simp [scale, mul, coeff]
  | cons a p ih =>
    intro i
    change coeff K (add K (scale K (K.mul c a) q) (K.zero :: mul K (scale K c p) q)) i =
           coeff K (scale K c (add K (scale K a q) (K.zero :: mul K p q))) i
    rw [coeff_add, coeff_scale, coeff_scale, coeff_add, coeff_scale, K.mul_add]
    cases i with
    | zero => simp [coeff, K.mul_zero, K.mul_assoc]
    | succ i =>
      simp only [coeff, K.mul_assoc]
      have := ih i; rw [coeff_scale] at this
      exact congrArg (fun t => K.add (K.mul c (K.mul a (coeff K q (i + 1)))) t) this

theorem mul_zero_right (p : List F) : pEq K (mul K p []) [] := by
  induction p with
  | nil => exact pEq_refl K []
  | cons a p ih =>
    intro i; simp only [mul, coeff_add, coeff_scale]
    cases i with
    | zero => simp [coeff, K.mul_zero, K.add_zero]
    | succ i =>
      have := ih i; simp only [coeff] at this ⊢
      rw [K.mul_zero, K.zero_add, this]

theorem mul_cons_right (p : List F) (b : F) (q : List F) :
    pEq K (mul K p (b :: q)) (add K (scale K b p) (K.zero :: mul K p q)) := by
  induction p with
  | nil =>
    intro i
    cases i with | zero => simp [mul, scale, add, coeff] | succ _ => simp [mul, scale, add, coeff]
  | cons a p ih =>
    intro i
    change coeff K (add K (scale K a (b :: q)) (K.zero :: mul K p (b :: q))) i =
           coeff K (add K (scale K b (a :: p)) (K.zero :: add K (scale K a q) (K.zero :: mul K p q))) i
    cases i with
    | zero => simp [coeff_add, coeff_scale, coeff, K.add_zero, K.mul_comm]
    | succ i =>
      have hi := ih i
      simp only [coeff_add, coeff_scale, coeff] at hi ⊢
      rw [hi]
      calc K.add (K.mul a (coeff K q i)) (K.add (K.mul b (coeff K p i)) (coeff K (K.zero :: mul K p q) i))
          = K.add (K.mul b (coeff K p i)) (K.add (K.mul a (coeff K q i)) (coeff K (K.zero :: mul K p q) i)) := by
              rw [← K.add_assoc, K.add_comm (K.mul a _), K.add_assoc]

theorem mul_comm (p q : List F) : pEq K (mul K p q) (mul K q p) := by
  induction p with
  | nil => exact pEq_symm K (mul_zero_right K q)
  | cons a p ih =>
    intro i
    rw [show mul K (a :: p) q = add K (scale K a q) (K.zero :: mul K p q) from rfl]
    have hc := mul_cons_right K q a p i
    rw [coeff_add, hc, coeff_add]
    cases i with
    | zero => rfl
    | succ i => simp only [coeff]; rw [ih i]

theorem add_mul (p q r : List F) : pEq K (mul K (add K p q) r) (add K (mul K p r) (mul K q r)) := by
  induction p generalizing q with
  | nil => intro i; rw [coeff_add]; show coeff K (mul K q r) i = K.add K.zero (coeff K (mul K q r) i); exact (K.zero_add _).symm
  | cons a p ih =>
    cases q with
    | nil => intro i; rw [coeff_add]; show coeff K (mul K (a :: p) r) i = K.add (coeff K (mul K (a :: p) r) i) K.zero; exact (K.add_zero _).symm
    | cons b q =>
      intro i
      change coeff K (add K (scale K (K.add a b) r) (K.zero :: mul K (add K p q) r)) i =
             coeff K (add K (add K (scale K a r) (K.zero :: mul K p r))
                            (add K (scale K b r) (K.zero :: mul K q r))) i
      simp only [coeff_add, coeff_scale, K.add_mul]
      cases i with
      | zero => simp [coeff, K.add_zero]
      | succ i =>
        simp only [coeff, ih q i]
        rw [coeff_add]
        calc K.add (K.add (K.mul a (coeff K r (i + 1))) (K.mul b (coeff K r (i + 1))))
                   (K.add (coeff K (mul K p r) i) (coeff K (mul K q r) i))
            = K.add (K.mul a (coeff K r (i + 1)))
                    (K.add (K.mul b (coeff K r (i + 1)))
                           (K.add (coeff K (mul K p r) i) (coeff K (mul K q r) i))) := K.add_assoc ..
          _ = K.add (K.mul a (coeff K r (i + 1)))
                    (K.add (coeff K (mul K p r) i)
                           (K.add (K.mul b (coeff K r (i + 1))) (coeff K (mul K q r) i))) := by
                congr 1; rw [← K.add_assoc, K.add_comm (K.mul b _), K.add_assoc]
          _ = K.add (K.add (K.mul a (coeff K r (i + 1))) (coeff K (mul K p r) i))
                    (K.add (K.mul b (coeff K r (i + 1))) (coeff K (mul K q r) i)) := (K.add_assoc ..).symm

theorem mul_add (p q r : List F) : pEq K (mul K p (add K q r)) (add K (mul K p q) (mul K p r)) :=
  pEq_trans K (mul_comm K p (add K q r)) <|
  pEq_trans K (add_mul K q r p) <|
  add_congr K (mul_comm K q p) (mul_comm K r p)

theorem mul_congr_left {p1 p2 : List F} (q : List F) (h : pEq K p1 p2) :
    pEq K (mul K p1 q) (mul K p2 q) := by
  have h1 := (pEq_iff_trim_eq K).mp h
  have htrim : ∀ (p r : List F), pEq K (mul K (trim K p) r) (mul K p r) := by
    intro p r
    induction p with
    | nil => exact pEq_refl K _
    | cons a p ih =>
      intro i
      simp only [trim]
      cases ht : trim K p with
      | nil =>
        have h0 : ∀ j, coeff K (mul K p r) j = K.zero := fun j => by
          have := ih j; rw [ht] at this; simpa [mul, coeff] using this.symm
        by_cases ha : a = K.zero
        · simp only [ha, ite_true, mul, coeff_add, coeff_scale, K.zero_mul, K.zero_add]
          cases i with | zero => rfl | succ i => exact (h0 i).symm
        · simp only [ha, ite_false, mul, coeff_add, coeff_scale]
          cases i with | zero => simp [coeff] | succ i => simp [coeff, h0 i]
      | cons b bs =>
        simp only [mul, coeff_add, coeff_scale]
        cases i with
        | zero => rfl
        | succ i =>
          have := ih i; rw [ht] at this; simp only [coeff] at this ⊢
          change K.add (K.mul a (coeff K r (i + 1))) (coeff K (mul K (b :: bs) r) i) = _
          rw [this]
  exact pEq_trans K (pEq_symm K (htrim p1 q))
    (pEq_trans K (fun i => by rw [h1]) (htrim p2 q))

theorem mul_congr {p1 p2 q1 q2 : List F} (hp : pEq K p1 p2) (hq : pEq K q1 q2) :
    pEq K (mul K p1 q1) (mul K p2 q2) :=
  pEq_trans K (mul_congr_left K q1 hp) <|
  pEq_trans K (mul_comm K p2 q1) <|
  pEq_trans K (mul_congr_left K p2 hq) (mul_comm K q2 p2)

theorem mul_one (p : List F) : pEq K (mul K p [K.one]) p := by
  induction p with
  | nil => exact pEq_refl K []
  | cons a p ih =>
    intro i
    change coeff K (add K (scale K a [K.one]) (K.zero :: mul K p [K.one])) i = coeff K (a :: p) i
    rw [coeff_add, coeff_scale]
    cases i with
    | zero => simp [coeff, K.mul_one, K.add_zero]
    | succ i => simp [coeff, K.mul_zero, K.zero_add, ih i]

theorem one_mul (p : List F) : pEq K (mul K [K.one] p) p :=
  pEq_trans K (mul_comm K [K.one] p) (mul_one K p)

theorem mul_shift_left (p q : List F) :
    pEq K (mul K (K.zero :: p) q) (K.zero :: mul K p q) := fun i => by
  change coeff K (add K (scale K K.zero q) (K.zero :: mul K p q)) i = coeff K (K.zero :: mul K p q) i
  rw [coeff_add, coeff_scale, K.zero_mul, K.zero_add]

theorem mul_assoc (p q r : List F) : pEq K (mul K (mul K p q) r) (mul K p (mul K q r)) := by
  induction p with
  | nil => exact pEq_refl K []
  | cons a p ih =>
    calc pEq K (mul K (add K (scale K a q) (K.zero :: mul K p q)) r)
               (add K (scale K a (mul K q r)) (K.zero :: mul K p (mul K q r)))
      := pEq_trans K (add_mul K (scale K a q) (K.zero :: mul K p q) r) <|
         add_congr K (scale_mul_left K a q r) <|
         pEq_trans K (mul_shift_left K (mul K p q) r) fun i => by
           cases i with
           | zero => rfl
           | succ i => exact ih i

theorem divMod_spec (a b : List F) (hb : trim K b ≠ []) :
    (trim K (divMod K a b).2).length < (trim K b).length ∧
    pEq K a (add K (mul K (divMod K a b).1 b) (divMod K a b).2) := by
  have h := divModFuel_spec K b hb (trim K a).length a (Nat.le_refl _)
  unfold divMod
  rcases hdm : divModFuel K b (trim K a).length a with ⟨q, r⟩
  rw [hdm] at h; exact h

/-- Leading term and degree of product of two nonzero polynomials over a field. -/
theorem trim_len_mul (a b : List F) (ha : trim K a ≠ []) (hb : trim K b ≠ []) :
    (trim K (mul K a b)).length + 1 = (trim K a).length + (trim K b).length := by
  let ta := trim K a; let tb := trim K b
  have hpos_a : 0 < ta.length := by cases h : trim K a with | nil => exact absurd h ha | cons _ _ => change 0 < (trim K a).length; rw [h]; simp
  have hpos_b : 0 < tb.length := by cases h : trim K b with | nil => exact absurd h hb | cons _ _ => change 0 < (trim K b).length; rw [h]; simp
  have htop : coeff K (mul K a b) (ta.length + tb.length - 2) = K.mul (lead K a) (lead K b) := by
    have hmul_eq := mul_congr K (pEq_symm K (pEq_trim K a)) (pEq_symm K (pEq_trim K b))
    rw [hmul_eq (ta.length + tb.length - 2)]
    have hcoeff_mul : ∀ (p q : List F) (n : Nat),
        coeff K (mul K p q) n = sumN K (n + 1) (fun k => K.mul (coeff K p k) (coeff K q (n - k))) := by
      intro p
      induction p with
      | nil =>
        intro q n; symm; exact sumN_zero K _ _ (fun _ _ => K.zero_mul _)
      | cons x p ihp =>
        intro q n
        rw [show mul K (x :: p) q = add K (scale K x q) (K.zero :: mul K p q) from rfl,
            coeff_add, coeff_scale]
        cases n with
        | zero => simp [sumN, coeff, K.zero_add, K.add_zero]
        | succ n =>
          simp only [coeff, ihp q n]
          have hsplit : ∀ m, sumN K (m + 1) (fun k => K.mul (coeff K (x :: p) k) (coeff K q (n + 1 - k))) =
              K.add (K.mul x (coeff K q (n + 1))) (sumN K m (fun k => K.mul (coeff K p k) (coeff K q (n - k)))) := by
            intro m; induction m with
            | zero => simp [sumN, coeff, K.zero_add, K.add_zero]
            | succ m ihm =>
              rw [show sumN K (m + 2) _ = K.add (sumN K (m + 1) _) _ from rfl, ihm,
                  show sumN K (m + 1) (fun k => K.mul (coeff K p k) (coeff K q (n - k))) =
                      K.add (sumN K m _) _ from rfl,
                  K.add_assoc]; simp [coeff]
          exact (hsplit (n + 1)).symm
    rw [hcoeff_mul]
    have hsingle : ∀ m, m <= ta.length + tb.length - 2 ->
        sumN K (m + 1) (fun k => K.mul (coeff K ta k) (coeff K tb (ta.length + tb.length - 2 - k))) =
        if m < ta.length - 1 then K.zero else K.mul (coeff K ta (ta.length - 1)) (coeff K tb (tb.length - 1)) := by
      intro m hm
      induction m with
      | zero =>
        by_cases h0 : 0 < ta.length - 1
        · simp only [h0, ite_true, sumN, K.zero_add]
          have hge : tb.length <= ta.length + tb.length - 2 - 0 := by omega
          rw [show coeff K tb (ta.length + tb.length - 2 - 0) = K.zero by
            exact coeff_eq_zero_of_ge_trim K (by rw [show trim K tb = tb from trim_idem K b]; exact hge), K.mul_zero]
        · have ha1 : ta.length = 1 := by omega
          simp only [sumN, K.zero_add, ha1, Nat.sub_self]
          exact congrArg (K.mul (coeff K ta 0)) (congrArg (coeff K tb) (by omega))
      | succ m ihm =>
        rw [show sumN K (m + 2) _ = K.add (sumN K (m + 1) _) _ from rfl, ihm (by omega)]
        by_cases hm_lt : m < ta.length - 1
        · simp only [hm_lt, ite_true, K.zero_add]
          by_cases hm1 : m + 1 < ta.length - 1
          · simp only [hm1, ite_true]
            have hge : tb.length <= ta.length + tb.length - 2 - (m + 1) := by omega
            have htb0 : coeff K tb (ta.length + tb.length - 2 - (m + 1)) = K.zero :=
              coeff_eq_zero_of_ge_trim K (by rw [show trim K tb = tb from trim_idem K b]; exact hge)
            rw [htb0, K.mul_zero]
          · have heq : m + 1 = ta.length - 1 := by omega
            simp only [heq, Nat.lt_irrefl, ite_false]
            exact congrArg (K.mul (coeff K ta (ta.length - 1))) (congrArg (coeff K tb) (by omega))
        · have hm1 : ¬ (m + 1 < ta.length - 1) := by omega
          simp only [hm_lt, hm1, ite_false]
          have hge : ta.length <= m + 1 := by omega
          have hta0 : coeff K ta (m + 1) = K.zero :=
            coeff_eq_zero_of_ge_trim K (by rw [show trim K ta = ta from trim_idem K a]; exact hge)
          rw [hta0, K.zero_mul, K.add_zero]
    rw [hsingle (ta.length + tb.length - 2) (Nat.le_refl _)]
    have : ¬ (ta.length + tb.length - 2 < ta.length - 1) := by omega
    simp only [this, ite_false]
    rw [show ta.length - 1 = (trim K a).length - 1 from rfl,
        show tb.length - 1 = (trim K b).length - 1 from rfl,
        coeff_trim, coeff_trim, ← lead_eq_coeff_last K ha, ← lead_eq_coeff_last K hb]
  have htop_nz : coeff K (mul K a b) (ta.length + tb.length - 2) ≠ K.zero := by
    rw [htop]
    intro h0
    rcases K.mul_eq_zero h0 with h1 | h2
    · exact trim_cons_lead_ne_zero K ha h1
    · exact trim_cons_lead_ne_zero K hb h2
  have hge : ta.length + tb.length - 1 <= (trim K (mul K a b)).length := by
    apply Classical.byContradiction; intro hlt
    exact htop_nz (coeff_eq_zero_of_ge_trim K (by omega))
  have hle : (trim K (mul K a b)).length <= ta.length + tb.length - 1 := by
    have hcoeff_zero : ∀ i, ta.length + tb.length - 1 <= i -> coeff K (mul K a b) i = K.zero := by
      intro i hi
      rw [mul_congr K (pEq_symm K (pEq_trim K a)) (pEq_symm K (pEq_trim K b)) i]
      have haux : ∀ (p q : List F) j, p.length + q.length <= j + 1 -> coeff K (mul K p q) j = K.zero := by
        intro p
        induction p with
        | nil => intro _ _ _; rfl
        | cons x p ihp =>
          intro q j hj
          rw [show mul K (x :: p) q = add K (scale K x q) (K.zero :: mul K p q) from rfl,
              coeff_add, coeff_scale]
          have hq0 : coeff K q j = K.zero := by
            have : q.length <= j := by simp at hj; omega
            have h0 : ∀ (l : List F) k, l.length <= k -> coeff K l k = K.zero := by
              intro l; induction l with
              | nil => intro _ _; rfl
              | cons _ _ ihl => intro k hk; cases k with | zero => simp at hk | succ k => exact ihl k (by simp at hk; omega)
            exact h0 q j this
          rw [hq0, K.mul_zero, K.zero_add]
          cases j with
          | zero => rfl
          | succ j => exact ihp q j (by simp at hj; omega)
      exact haux ta tb i (by omega)
    apply Classical.byContradiction; intro hgt
    have hne : trim K (mul K a b) ≠ [] := fun h => by rw [h] at hgt; simp at hgt
    have hlead := trim_cons_lead_ne_zero K hne
    rw [lead_eq_coeff_last K hne, hcoeff_zero _ (by omega)] at hlead
    exact hlead rfl
  have hta_l : ta.length = (trim K a).length := rfl
  have htb_l : tb.length = (trim K b).length := rfl
  omega

theorem mul_ne_zero {a b : List F} (ha : trim K a ≠ []) (hb : trim K b ≠ []) :
    trim K (mul K a b) ≠ [] := by
  intro h
  have := trim_len_mul K a b ha hb
  rw [h] at this
  have hpa : 0 < (trim K a).length := by cases ht : trim K a with | nil => exact absurd ht ha | cons _ _ => simp
  have hpb : 0 < (trim K b).length := by cases ht : trim K b with | nil => exact absurd ht hb | cons _ _ => simp
  simp at this; omega

/-- Every polynomial of degree `>= 1` has an irreducible factor. -/
theorem exists_irred_factor (f : List F) (hf : 2 <= (trim K f).length) :
    ∃ g : List F, Irred K g ∧ dvd K g f := by
  have hstrong : ∀ n (p : List F), (trim K p).length = n -> 2 <= n ->
      ∃ g : List F, Irred K g ∧ dvd K g p := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hlen hn
      by_cases hi : Irred K p
      · exact ⟨p, hi, ⟨[K.one], pEq_symm K (one_mul K p)⟩⟩
      · have hnot : ¬ ∀ a b, pEq K p (mul K a b) -> (trim K a).length <= 1 ∨ (trim K b).length <= 1 :=
          fun hall => hi ⟨by omega, hall⟩
        rcases Classical.not_forall.mp hnot with ⟨a, ha'⟩
        rcases Classical.not_forall.mp ha' with ⟨b, hb'⟩
        rcases Classical.not_imp.mp hb' with ⟨hpab, hdeg⟩
        have ha2 : 2 <= (trim K a).length := by
          apply Classical.byContradiction; intro h; exact hdeg (Or.inl (by omega))
        have hb2 : 2 <= (trim K b).length := by
          apply Classical.byContradiction; intro h; exact hdeg (Or.inr (by omega))
        have hane : trim K a ≠ [] := fun h => by rw [h] at ha2; simp at ha2
        have hbne : trim K b ≠ [] := fun h => by rw [h] at hb2; simp at hb2
        have hmul_len := trim_len_mul K a b hane hbne
        have hp_eq := (pEq_iff_trim_eq K).mp hpab
        rw [← hp_eq, hlen] at hmul_len
        rcases ih (trim K a).length (by omega) a rfl ha2 with ⟨g, hg_irr, ⟨q, hq⟩⟩
        refine ⟨g, hg_irr, ⟨mul K b q, ?_⟩⟩
        exact pEq_trans K hpab <|
          pEq_trans K (mul_congr_left K b hq) <|
          pEq_trans K (mul_comm K (mul K q g) b) (pEq_symm K (mul_assoc K b q g))
  exact hstrong (trim K f).length f rfl hf

/-- Extended Euclidean algorithm / Bezout identity for polynomials over `K`. -/
theorem exists_bezout (a b : List F) (hne : trim K a ≠ [] ∨ trim K b ≠ []) :
    ∃ (u v g : List F), trim K g ≠ [] ∧
      pEq K g (add K (mul K u a) (mul K v b)) ∧ dvd K g a ∧ dvd K g b := by
  have hstrong : ∀ n (a b : List F), (trim K b).length = n ->
      (trim K a ≠ [] ∨ trim K b ≠ []) ->
      ∃ (u v g : List F), trim K g ≠ [] ∧
        pEq K g (add K (mul K u a) (mul K v b)) ∧ dvd K g a ∧ dvd K g b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hlen hne
      by_cases hb0 : trim K b = []
      · have ha0 : trim K a ≠ [] := hne.resolve_right (fun h => h hb0)
        refine ⟨[K.one], [], a, ha0, ?_, ⟨[K.one], pEq_symm K (one_mul K a)⟩, ⟨[], ?_⟩⟩
        · intro i
          rw [coeff_add, one_mul K a i]
          have : coeff K (mul K [] b) i = K.zero := rfl
          rw [this, K.add_zero]
        · intro i
          rw [← coeff_trim K b i, hb0]; rfl
      · have hdm := divMod_spec K a b hb0
        let q := (divMod K a b).1
        let r := (divMod K a b).2
        have hr_lt : (trim K r).length < n := by rw [← hlen]; exact hdm.1
        rcases ih (trim K r).length hr_lt b r rfl (Or.inl hb0) with ⟨u, v, g, hg_ne, hg_lin, hgb, hgr⟩
        -- g = u*b + v*(a - q*b) = v*a + (u - v*q)*b
        refine ⟨v, sub K u (mul K v q), g, hg_ne, ?_, ?_, hgb⟩
        · have hr_eq : pEq K r (sub K a (mul K q b)) := fun i => by
            have := hdm.2 i; rw [coeff_add] at this
            rw [coeff_sub]; apply K.add_left_cancel (a := coeff K (mul K q b) i)
            rw [K.add_comm (coeff K (mul K q b) i) (K.sub _ _), K.add_sub_cancel]; exact this.symm
          have hsub_mul : pEq K (mul K (sub K u (mul K v q)) b)
                              (sub K (mul K u b) (mul K v (mul K q b))) := by
            unfold sub
            have hneg_mul : ∀ (x y : List F), pEq K (mul K (neg K x) y) (neg K (mul K x y)) := by
              intro x y
              have h0 : pEq K (add K (mul K (neg K x) y) (mul K x y)) [] :=
                pEq_trans K (pEq_symm K (add_mul K (neg K x) x y)) <|
                pEq_trans K (mul_congr_left K y (pEq_trans K (add_comm K (neg K x) x) (add_neg K x))) fun _ => rfl
              intro i
              have hi := h0 i; rw [coeff_add] at hi
              rw [coeff_neg]
              exact (K.neg_of_add_eq_zero (by rw [K.add_comm]; exact hi)).symm
            exact pEq_trans K (add_mul K u (neg K (mul K v q)) b) <|
              add_congr K (pEq_refl K _) (pEq_trans K (hneg_mul (mul K v q) b) (neg_congr K (mul_assoc K v q b)))
          have hmul_sub : pEq K (mul K v (sub K a (mul K q b)))
                              (sub K (mul K v a) (mul K v (mul K q b))) := by
            unfold sub
            have hneg_r : ∀ (x y : List F), pEq K (mul K x (neg K y)) (neg K (mul K x y)) := by
              intro x y
              have h0 : pEq K (add K (mul K x (neg K y)) (mul K x y)) [] :=
                pEq_trans K (pEq_symm K (mul_add K x (neg K y) y)) <|
                pEq_trans K (mul_congr K (pEq_refl K x) (pEq_trans K (add_comm K (neg K y) y) (add_neg K y)))
                  (mul_zero_right K x)
              intro j
              have hj := h0 j; rw [coeff_add] at hj
              rw [coeff_neg]
              exact (K.neg_of_add_eq_zero (by rw [K.add_comm]; exact hj)).symm
            exact pEq_trans K (mul_add K v a (neg K (mul K q b))) <|
              add_congr K (pEq_refl K _) (hneg_r v (mul K q b))
          intro i
          rw [hg_lin i, coeff_add, coeff_add, hsub_mul i, coeff_sub]
          have hvr := mul_congr K (pEq_refl K v) hr_eq i
          rw [hvr, hmul_sub i, coeff_sub, K.sub_eq_add_neg, K.sub_eq_add_neg]
          rw [← K.add_assoc, K.add_comm (coeff K (mul K u b) i), K.add_assoc]
        · rcases hgb with ⟨s1, hs1⟩
          rcases hgr with ⟨s2, hs2⟩
          refine ⟨add K (mul K q s1) s2, ?_⟩
          exact pEq_trans K hdm.2 <|
            pEq_trans K (add_congr K (mul_congr K (pEq_refl K q) hs1) hs2) <|
            pEq_trans K (add_congr K (pEq_symm K (mul_assoc K q s1 g)) (pEq_refl K _)) <|
            pEq_symm K (add_mul K (mul K q s1) s2 g)
  exact hstrong (trim K b).length a b rfl hne

/-- If `f` is irreducible and `f ∤ a`, then `u * a + v * f ≡ 1` for some `u, v`. -/
theorem bezout_of_irred_not_dvd {f a : List F} (hf : Irred K f) (hnd : ¬ dvd K f a) :
    ∃ u v : List F, pEq K (add K (mul K u a) (mul K v f)) [K.one] := by
  have hf_ne : trim K f ≠ [] := fun h => by have := hf.1; rw [h] at this; simp at this
  rcases exists_bezout K a f (Or.inr hf_ne) with ⟨u, v, g, hg_ne, hg_lin, hga, ⟨q, hq⟩⟩
  rcases hf.2 q g hq with hq1 | hg1
  · exfalso; apply hnd
    have hq_ne : trim K q ≠ [] := fun h => by
      have := mul_congr_left K g (pEq_symm K (pEq_trim K q))
      rw [h] at this
      exact hf_ne ((pEq_iff_trim_eq K).mp (pEq_trans K hq this))
    have hq_len : (trim K q).length = 1 := by
      have : 0 < (trim K q).length := by cases ht : trim K q with | nil => exact absurd ht hq_ne | cons _ _ => simp
      omega
    let qc := coeff K (trim K q) 0
    have hqc_nz : qc ≠ K.zero := by
      have hld := trim_cons_lead_ne_zero K hq_ne
      rw [lead_eq_coeff_last K hq_ne, hq_len] at hld
      simpa [qc, coeff_trim] using hld
    have hq_eq : pEq K q [qc] := fun i => by
      rw [← coeff_trim K q i]
      cases i with
      | zero => rfl
      | succ i => rw [coeff_eq_zero_of_ge_trim K (by rw [trim_idem]; omega)]; rfl
    rcases hga with ⟨s, hs⟩
    refine ⟨scale K (K.inv qc) s, ?_⟩
    exact pEq_trans K hs <|
      pEq_trans K (mul_congr K (pEq_refl K s) (pEq_trans K (pEq_symm K (one_mul K g)) <|
        pEq_trans K (mul_congr_left K g (show pEq K [K.one] [K.mul (K.inv qc) qc] from fun i => by
          cases i with | zero => simp [coeff, K.inv_mul hqc_nz] | succ _ => rfl)) <|
        pEq_trans K (mul_congr_left K g (show pEq K [K.mul (K.inv qc) qc] (mul K [K.inv qc] q) from by
          have := mul_congr K (pEq_refl K [K.inv qc]) (pEq_symm K hq_eq)
          intro i; rw [← this i]; cases i with
          | zero => simp [mul, scale, add, coeff, K.add_zero]
          | succ i => simp [mul, scale, add, coeff])) <|
        pEq_trans K (mul_assoc K [K.inv qc] q g) (mul_congr K (pEq_refl K [K.inv qc]) (pEq_symm K hq)))) <|
      pEq_trans K (pEq_symm K (mul_assoc K s [K.inv qc] f)) <|
      mul_congr_left K f (by
        intro i; rw [mul_comm K s [K.inv qc] i]
        change coeff K (add K (scale K (K.inv qc) s) (K.zero :: mul K [] s)) i = coeff K (scale K (K.inv qc) s) i
        cases i with
        | zero => simp [coeff_add, coeff, K.add_zero]
        | succ i => rw [coeff_add]; show K.add (coeff K (scale K (K.inv qc) s) (i + 1)) K.zero = _; exact K.add_zero _)
  · have hg_pos : 0 < (trim K g).length := by cases ht : trim K g with | nil => exact absurd ht hg_ne | cons _ _ => simp
    have hg_len : (trim K g).length = 1 := by omega
    let gc := coeff K (trim K g) 0
    have hgc_nz : gc ≠ K.zero := by
      have hld := trim_cons_lead_ne_zero K hg_ne
      rw [lead_eq_coeff_last K hg_ne, hg_len] at hld
      simpa [gc, coeff_trim] using hld
    have hg_eq : pEq K g [gc] := fun i => by
      rw [← coeff_trim K g i]
      cases i with
      | zero => rfl
      | succ i => rw [coeff_eq_zero_of_ge_trim K (by rw [trim_idem]; omega)]; rfl
    refine ⟨scale K (K.inv gc) u, scale K (K.inv gc) v, ?_⟩
    exact pEq_trans K (add_congr K (scale_mul_left K (K.inv gc) u a) (scale_mul_left K (K.inv gc) v f)) <|
      pEq_trans K (pEq_symm K (scale_add K (K.inv gc) (mul K u a) (mul K v f))) <|
      fun i => by
        rw [coeff_scale, ← hg_lin i, hg_eq i]
        cases i with
        | zero => simp [coeff, K.inv_mul hgc_nz]
        | succ i => simp [coeff, K.mul_zero]

end Poly

/-! ### Section 7: Quotient field `K[X]/(f)`, splitting fields, `GF(p^r)`, and main theorem -/

section FieldExtensions

/-- Quotient carrier `K[X] / (f)` represented by trimmed polynomials of length `< (trim f).length`. -/
structure QuotF (F : Type) (K : FinField F) (f : List F) where
  val : List F
  htrim : Poly.trim K val = val
  hlt : val.length < (Poly.trim K f).length

theorem QuotF.ext {F : Type} {K : FinField F} {f : List F} {x y : QuotF F K f}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

/-- All lists over `elems` of length `<= n`. -/
def allListsUpTo {F : Type} (elems : List F) : Nat -> List (List F)
  | 0 => [[]]
  | n + 1 =>
    [] :: (elems.flatMap fun a => (allListsUpTo elems n).map fun l => a :: l)

theorem mem_allListsUpTo {F : Type} {elems : List F} (hall : ∀ x : F, x ∈ elems)
    (l : List F) (n : Nat) (hl : l.length <= n) : l ∈ allListsUpTo elems n := by
  induction n generalizing l with
  | zero =>
    have : l = [] := by cases l with | nil => rfl | cons _ _ => simp at hl
    subst this; simp [allListsUpTo]
  | succ n ih =>
    cases l with
    | nil => simp [allListsUpTo]
    | cons a l =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨a, hall a, ?_⟩
      refine List.mem_map.mpr ⟨l, ih l (by simp at hl; omega), rfl⟩

noncomputable def dedupGeneric {α : Type} : List α -> List α
  | [] => []
  | x :: xs =>
    let _ : Decidable (x ∈ dedupGeneric xs) := Classical.propDecidable _
    let rest := dedupGeneric xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedupGeneric {α : Type} {x : α} {xs : List α} :
    x ∈ dedupGeneric xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupGeneric]
  | cons y ys ih =>
    simp only [dedupGeneric]
    by_cases h : y ∈ dedupGeneric ys
    · simp only [h, ite_true, ih, List.mem_cons]
      refine ⟨Or.inr, fun h' => ?_⟩
      rcases h' with rfl | hx
      · exact ih.mp h
      · exact hx
    · simp only [h, ite_false, List.mem_cons, ih]

theorem nodup_dedupGeneric {α : Type} (xs : List α) : (dedupGeneric xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [dedupGeneric]
    by_cases h : y ∈ dedupGeneric ys
    · simp only [h, ite_true]; exact ih
    · simp only [h, ite_false]; exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Build the list of all elements of `QuotF F K f` (deduped). -/
noncomputable def quotElems {F : Type} (K : FinField F) (f : List F) :
    List (QuotF F K f) :=
  let raw := (allListsUpTo K.elems (Poly.trim K f).length).filterMap fun l =>
    let _ : Decidable (Poly.trim K l = l ∧ l.length < (Poly.trim K f).length) := Classical.propDecidable _
    if h : Poly.trim K l = l ∧ l.length < (Poly.trim K f).length then
      some ⟨l, h.1, h.2⟩
    else none
  dedupGeneric raw

theorem mem_quotElems {F : Type} (K : FinField F) (f : List F)
    (x : QuotF F K f) : x ∈ quotElems K f := by
  unfold quotElems
  rw [mem_dedupGeneric, List.mem_filterMap]
  refine ⟨x.val, mem_allListsUpTo K.mem_elems x.val _ (Nat.le_of_lt x.hlt), ?_⟩
  have hx : Poly.trim K x.val = x.val ∧ x.val.length < (Poly.trim K f).length := ⟨x.htrim, x.hlt⟩
  simp only [hx, and_self, dite_true]

/-- Helper: `f` divides `a - b` iff `divMod a f` and `divMod b f` have equal trimmed remainders. -/
theorem mod_eq_of_dvd_sub {F : Type} (K : FinField F) {f a b : List F}
    (hf_ne : Poly.trim K f ≠ []) (hd : Poly.dvd K f (Poly.sub K a b)) :
    Poly.trim K (Poly.divMod K a f).2 = Poly.trim K (Poly.divMod K b f).2 := by
  have ha := Poly.divMod_spec K a f hf_ne
  have hb := Poly.divMod_spec K b f hf_ne
  rcases hd with ⟨q, hq⟩
  let ra := Poly.trim K (Poly.divMod K a f).2
  let rb := Poly.trim K (Poly.divMod K b f).2
  by_cases heq : ra = rb
  · exact heq
  · exfalso
    have hdiff_ne : Poly.trim K (Poly.sub K ra rb) ≠ [] := by
      intro h0
      have hpeq : Poly.pEq K ra rb := fun i => by
        have : Poly.coeff K (Poly.sub K ra rb) i = K.zero := by
          rw [← Poly.coeff_trim K _ i, h0]; rfl
        rw [Poly.coeff_sub] at this
        exact K.eq_of_sub_eq_zero this
      exact heq (by
        have h1 : ra = rb := by
          have ht := (Poly.pEq_iff_trim_eq K).mp hpeq
          change Poly.trim K (Poly.trim K (Poly.divMod K a f).2) = Poly.trim K (Poly.trim K (Poly.divMod K b f).2) at ht
          rw [Poly.trim_idem, Poly.trim_idem] at ht
          exact ht
        exact h1)
    have hdiff_lt : (Poly.trim K (Poly.sub K ra rb)).length < (Poly.trim K f).length := by
      have h1 := Poly.trim_len_sub_le K ra rb
      have hra : (Poly.trim K ra).length < (Poly.trim K f).length := by rw [Poly.trim_idem]; exact ha.1
      have hrb : (Poly.trim K rb).length < (Poly.trim K f).length := by rw [Poly.trim_idem]; exact hb.1
      omega
    -- Also ra - rb = (q - qa + qb) * f, contradiction with degree < deg f!
    let qa := (Poly.divMod K a f).1
    let qb := (Poly.divMod K b f).1
    let t := Poly.sub K (Poly.sub K q qa) (Poly.neg K qb)
    have ht_eq : Poly.pEq K (Poly.sub K ra rb) (Poly.mul K t f) := by
      intro i
      rw [Poly.coeff_sub, Poly.coeff_trim, Poly.coeff_trim]
      have hda := ha.2 i; rw [Poly.coeff_add] at hda
      have hdb := hb.2 i; rw [Poly.coeff_add] at hdb
      have hqi := hq i; rw [Poly.coeff_sub] at hqi
      have ht_c : Poly.coeff K (Poly.mul K t f) i =
                  K.sub (K.sub (Poly.coeff K (Poly.mul K q f) i) (Poly.coeff K (Poly.mul K qa f) i))
                        (K.neg (Poly.coeff K (Poly.mul K qb f) i)) := by
        have hsub_m : ∀ p1 p2, Poly.pEq K (Poly.mul K (Poly.sub K p1 p2) f)
                                         (Poly.sub K (Poly.mul K p1 f) (Poly.mul K p2 f)) := by
          intro p1 p2
          have hneg_m : Poly.pEq K (Poly.mul K (Poly.neg K p2) f) (Poly.neg K (Poly.mul K p2 f)) := by
            have h0 : Poly.pEq K (Poly.add K (Poly.mul K (Poly.neg K p2) f) (Poly.mul K p2 f)) [] :=
              Poly.pEq_trans K (Poly.pEq_symm K (Poly.add_mul K (Poly.neg K p2) p2 f)) <|
              Poly.pEq_trans K (Poly.mul_congr_left K f (Poly.pEq_trans K (Poly.add_comm K (Poly.neg K p2) p2) (Poly.add_neg K p2))) fun _ => rfl
            intro j; have hj := h0 j; rw [Poly.coeff_add] at hj; rw [Poly.coeff_neg]
            exact (K.neg_of_add_eq_zero (by rw [K.add_comm]; exact hj)).symm
          exact Poly.pEq_trans K (Poly.add_mul K p1 (Poly.neg K p2) f) (Poly.add_congr K (Poly.pEq_refl K _) hneg_m)
        have hneg_m : Poly.pEq K (Poly.mul K (Poly.neg K qb) f) (Poly.neg K (Poly.mul K qb f)) := by
          have h0 : Poly.pEq K (Poly.add K (Poly.mul K (Poly.neg K qb) f) (Poly.mul K qb f)) [] :=
            Poly.pEq_trans K (Poly.pEq_symm K (Poly.add_mul K (Poly.neg K qb) qb f)) <|
            Poly.pEq_trans K (Poly.mul_congr_left K f (Poly.pEq_trans K (Poly.add_comm K (Poly.neg K qb) qb) (Poly.add_neg K qb))) fun _ => rfl
          intro j; have hj := h0 j; rw [Poly.coeff_add] at hj; rw [Poly.coeff_neg]
          exact (K.neg_of_add_eq_zero (by rw [K.add_comm]; exact hj)).symm
        rw [hsub_m (Poly.sub K q qa) (Poly.neg K qb) i, Poly.coeff_sub, hsub_m q qa i, Poly.coeff_sub, hneg_m i, Poly.coeff_neg]
      rw [ht_c, ← hqi, hda, hdb]
      simp only [K.sub_eq_add_neg, K.neg_neg]
      apply K.add_right_cancel (c := K.add (Poly.coeff K (Poly.mul K qa f) i) (K.add (Poly.coeff K (Poly.mul K qb f) i) (Poly.coeff K (Poly.divMod K b f).2 i)))
      -- Simplify both sides cleanly
      have hLHS : K.add (K.add (Poly.coeff K (Poly.divMod K a f).2 i) (K.neg (Poly.coeff K (Poly.divMod K b f).2 i)))
                        (K.add (Poly.coeff K (Poly.mul K qa f) i) (K.add (Poly.coeff K (Poly.mul K qb f) i) (Poly.coeff K (Poly.divMod K b f).2 i))) =
                  K.add (Poly.coeff K (Poly.mul K qa f) i) (K.add (Poly.coeff K (Poly.divMod K a f).2 i) (Poly.coeff K (Poly.mul K qb f) i)) := by
        let A := Poly.coeff K (Poly.mul K qa f) i
        let Ra := Poly.coeff K (Poly.divMod K a f).2 i
        let B := Poly.coeff K (Poly.mul K qb f) i
        let Rb := Poly.coeff K (Poly.divMod K b f).2 i
        change K.add (K.add Ra (K.neg Rb)) (K.add A (K.add B Rb)) = K.add A (K.add Ra B)
        calc K.add (K.add Ra (K.neg Rb)) (K.add A (K.add B Rb))
            = K.add (K.add Ra (K.neg Rb)) (K.add (K.add A B) Rb) := by rw [← K.add_assoc A B Rb]
          _ = K.add (K.add Ra (K.neg Rb)) (K.add Rb (K.add A B)) := by rw [K.add_comm (K.add A B) Rb]
          _ = K.add Ra (K.add (K.neg Rb) (K.add Rb (K.add A B))) := K.add_assoc ..
          _ = K.add Ra (K.add A B) := by rw [← K.add_assoc (K.neg Rb), K.neg_add_cancel, K.zero_add]
          _ = K.add A (K.add Ra B) := by rw [← K.add_assoc, K.add_comm Ra A, K.add_assoc]
      have hRHS : K.add (K.add (K.add (K.add (K.add (Poly.coeff K (Poly.mul K qa f) i) (Poly.coeff K (Poly.divMod K a f).2 i))
                                            (K.neg (K.add (Poly.coeff K (Poly.mul K qb f) i) (Poly.coeff K (Poly.divMod K b f).2 i))))
                                     (K.neg (Poly.coeff K (Poly.mul K qa f) i)))
                               (Poly.coeff K (Poly.mul K qb f) i))
                        (K.add (Poly.coeff K (Poly.mul K qa f) i) (K.add (Poly.coeff K (Poly.mul K qb f) i) (Poly.coeff K (Poly.divMod K b f).2 i))) =
                  K.add (Poly.coeff K (Poly.mul K qa f) i) (K.add (Poly.coeff K (Poly.divMod K a f).2 i) (Poly.coeff K (Poly.mul K qb f) i)) := by
        let A := Poly.coeff K (Poly.mul K qa f) i
        let Ra := Poly.coeff K (Poly.divMod K a f).2 i
        let B := Poly.coeff K (Poly.mul K qb f) i
        let Rb := Poly.coeff K (Poly.divMod K b f).2 i
        change K.add (K.add (K.add (K.add (K.add A Ra) (K.neg (K.add B Rb))) (K.neg A)) B) (K.add A (K.add B Rb)) = K.add A (K.add Ra B)
        calc K.add (K.add (K.add (K.add (K.add A Ra) (K.neg (K.add B Rb))) (K.neg A)) B) (K.add A (K.add B Rb))
            = K.add (K.add (K.add (K.add A Ra) (K.neg (K.add B Rb))) (K.neg A)) (K.add B (K.add A (K.add B Rb))) := K.add_assoc ..
          _ = K.add (K.add (K.add (K.add A Ra) (K.neg (K.add B Rb))) (K.neg A)) (K.add A (K.add (K.add B Rb) B)) := by
                congr 1; rw [← K.add_assoc, K.add_comm B A, K.add_assoc, K.add_comm B (K.add B Rb)]
          _ = K.add (K.add (K.add A Ra) (K.neg (K.add B Rb))) (K.add (K.neg A) (K.add A (K.add (K.add B Rb) B))) := K.add_assoc ..
          _ = K.add (K.add (K.add A Ra) (K.neg (K.add B Rb))) (K.add (K.add B Rb) B) := by
                rw [← K.add_assoc (K.neg A), K.neg_add_cancel, K.zero_add]
          _ = K.add (K.add A Ra) (K.add (K.neg (K.add B Rb)) (K.add (K.add B Rb) B)) := K.add_assoc ..
          _ = K.add (K.add A Ra) B := by
                rw [← K.add_assoc (K.neg (K.add B Rb)), K.neg_add_cancel, K.zero_add]
          _ = K.add A (K.add Ra B) := K.add_assoc ..
      rw [hLHS, hRHS]
    have ht_ne : Poly.trim K t ≠ [] := by
      intro h0
      have := Poly.mul_congr_left K f (Poly.pEq_symm K (Poly.pEq_trim K t))
      rw [h0] at this
      exact hdiff_ne ((Poly.pEq_iff_trim_eq K).mp (Poly.pEq_trans K ht_eq this))
    have hmul_len := Poly.trim_len_mul K t f ht_ne hf_ne
    rw [← (Poly.pEq_iff_trim_eq K).mp ht_eq] at hmul_len
    have ht_pos : 0 < (Poly.trim K t).length := by cases h : Poly.trim K t with | nil => exact absurd h ht_ne | cons _ _ => simp
    omega

/-- The quotient field `K[X] / (f)` for an irreducible polynomial `f` of degree `>= 1`. -/
noncomputable def quotField {F : Type} (K : FinField F) (f : List F) (hf : Poly.Irred K f) :
    FinField (QuotF F K f) :=
  have hf_ne : Poly.trim K f ≠ [] := fun h => by have := hf.1; rw [h] at this; simp at this
  have h0_lt : 0 < (Poly.trim K f).length := by have := hf.1; omega
  have h1_lt : 1 < (Poly.trim K f).length := hf.1
  let red (p : List F) : QuotF F K f :=
    ⟨Poly.trim K (Poly.divMod K p f).2, Poly.trim_idem K _, (Poly.divMod_spec K p f hf_ne).1⟩
  have hred_eq : ∀ {a b : List F}, Poly.dvd K f (Poly.sub K a b) -> red a = red b :=
    fun hd => QuotF.ext (mod_eq_of_dvd_sub K hf_ne hd)
  have hsub_red : ∀ a : List F, Poly.dvd K f (Poly.sub K a (red a).val) := fun a => by
    have hdm := Poly.divMod_spec K a f hf_ne
    refine ⟨(Poly.divMod K a f).1, fun i => ?_⟩
    rw [Poly.coeff_sub, Poly.coeff_trim, hdm.2 i, Poly.coeff_add, K.sub_eq_add_neg,
        K.add_assoc, K.add_neg, K.add_zero]
  have hred_self : ∀ x : QuotF F K f, red x.val = x := fun x =>
    QuotF.ext <| by
      have hdm := Poly.divMod_spec K x.val f hf_ne
      show Poly.trim K (Poly.divMod K x.val f).2 = x.val
      have heq_r : Poly.trim K (Poly.divMod K x.val f).2 = Poly.trim K x.val := by
        apply Poly.trim_eq_of_coeff_eq K
        have hq0 : Poly.trim K (Poly.divMod K x.val f).1 = [] := by
          apply Classical.byContradiction; intro hq_ne
          have hlen := Poly.trim_len_mul K (Poly.divMod K x.val f).1 f hq_ne hf_ne
          have hq_pos : 0 < (Poly.trim K (Poly.divMod K x.val f).1).length := by
            cases h : Poly.trim K (Poly.divMod K x.val f).1 with | nil => exact absurd h hq_ne | cons _ _ => simp
          have hsub_eq : Poly.pEq K (Poly.mul K (Poly.divMod K x.val f).1 f) (Poly.sub K x.val (Poly.divMod K x.val f).2) := fun i => by
            have := hdm.2 i; rw [Poly.coeff_add] at this
            rw [Poly.coeff_sub, this, K.sub_add_cancel]
          have hle := Poly.trim_len_sub_le K x.val (Poly.divMod K x.val f).2
          rw [← (Poly.pEq_iff_trim_eq K).mp hsub_eq, x.htrim] at hle
          have := x.hlt; have := hdm.1; omega
        intro i
        have := hdm.2 i; rw [Poly.coeff_add] at this
        have hmul0 : Poly.coeff K (Poly.mul K (Poly.divMod K x.val f).1 f) i = K.zero := by
          rw [← Poly.mul_congr_left K f (Poly.pEq_trim K _) i, hq0]; rfl
        rw [hmul0, K.zero_add] at this
        exact this.symm
      rw [heq_r, x.htrim]
  have hmul_sub_r : ∀ (a b c : List F), Poly.pEq K (Poly.mul K a (Poly.sub K b c)) (Poly.sub K (Poly.mul K a b) (Poly.mul K a c)) := fun a b c => by
    unfold Poly.sub
    have hneg_r : ∀ x y : List F, Poly.pEq K (Poly.mul K x (Poly.neg K y)) (Poly.neg K (Poly.mul K x y)) := fun x y => by
      have h0 : Poly.pEq K (Poly.add K (Poly.mul K x (Poly.neg K y)) (Poly.mul K x y)) [] :=
        Poly.pEq_trans K (Poly.pEq_symm K (Poly.mul_add K x (Poly.neg K y) y)) <|
        Poly.pEq_trans K (Poly.mul_congr K (Poly.pEq_refl K x) (Poly.pEq_trans K (Poly.add_comm K (Poly.neg K y) y) (Poly.add_neg K y)))
          (Poly.mul_zero_right K x)
      intro j; have hj := h0 j; rw [Poly.coeff_add] at hj; rw [Poly.coeff_neg]
      exact (K.neg_of_add_eq_zero (by rw [K.add_comm]; exact hj)).symm
    exact Poly.pEq_trans K (Poly.mul_add K a b (Poly.neg K c)) (Poly.add_congr K (Poly.pEq_refl K _) (hneg_r a c))
  have hsub_mul_l : ∀ (a b c : List F), Poly.pEq K (Poly.mul K (Poly.sub K a b) c) (Poly.sub K (Poly.mul K a c) (Poly.mul K b c)) := fun a b c =>
    Poly.pEq_trans K (Poly.mul_comm K (Poly.sub K a b) c) <|
    Poly.pEq_trans K (hmul_sub_r c a b) <|
    Poly.sub_congr K (Poly.mul_comm K c a) (Poly.mul_comm K c b)
  { zero := ⟨[], rfl, h0_lt⟩
    one := ⟨[K.one], by simp [Poly.trim, K.one_ne_zero], h1_lt⟩
    add := fun x y => ⟨Poly.trim K (Poly.add K x.val y.val), Poly.trim_idem K _, by
      have h := Poly.trim_len_add_le K x.val y.val; rw [x.htrim, y.htrim] at h
      have := x.hlt; have := y.hlt; omega⟩
    sub := fun x y => ⟨Poly.trim K (Poly.sub K x.val y.val), Poly.trim_idem K _, by
      have h := Poly.trim_len_sub_le K x.val y.val; rw [x.htrim, y.htrim] at h
      have := x.hlt; have := y.hlt; omega⟩
    neg := fun x => ⟨Poly.trim K (Poly.neg K x.val), Poly.trim_idem K _, by
      have h := Poly.trim_len_sub_le K [] x.val; rw [x.htrim] at h
      have hneg : Poly.pEq K (Poly.neg K x.val) (Poly.sub K [] x.val) := fun i => by
        rw [Poly.coeff_sub, Poly.coeff_neg]; show K.neg _ = K.sub K.zero _; rw [K.sub_eq_add_neg, K.zero_add]
      rw [(Poly.pEq_iff_trim_eq K).mp hneg]
      have := x.hlt; have h0 : (Poly.trim K ([] : List F)).length = 0 := rfl; omega⟩
    mul := fun x y => red (Poly.mul K x.val y.val)
    inv := fun x =>
      let _ : Decidable (Poly.dvd K f x.val) := Classical.propDecidable _
      if h : Poly.dvd K f x.val then ⟨[], rfl, h0_lt⟩
      else red (Classical.choose (Poly.bezout_of_irred_not_dvd K hf h))
    elems := quotElems K f
    elems_nodup := nodup_dedupGeneric _
    mem_elems := mem_quotElems K f
    one_ne_zero := fun h => by have := congrArg QuotF.val h; simp at this
    add_comm := fun x y => QuotF.ext ((Poly.pEq_iff_trim_eq K).mp (Poly.add_comm K x.val y.val))
    add_assoc := fun x y z => QuotF.ext <| by
      apply Poly.trim_eq_of_coeff_eq K; intro i
      simp only [Poly.coeff_trim, Poly.coeff_add, K.add_assoc]
    zero_add := fun x => QuotF.ext <| by
      change Poly.trim K x.val = x.val; exact x.htrim
    add_zero := fun x => QuotF.ext <| by
      change Poly.trim K (Poly.add K x.val []) = x.val
      rw [Poly.pEq_iff_trim_eq K |>.mp (Poly.add_zero K x.val), x.htrim]
    add_neg := fun x => QuotF.ext <| by
      change Poly.trim K (Poly.add K x.val (Poly.trim K (Poly.neg K x.val))) = Poly.trim K []
      apply Poly.trim_eq_of_coeff_eq K; intro i
      rw [Poly.coeff_add, Poly.coeff_trim, Poly.coeff_neg, K.add_neg]; rfl
    sub_eq_add_neg := fun x y => QuotF.ext <| by
      change Poly.trim K (Poly.sub K x.val y.val) = Poly.trim K (Poly.add K x.val (Poly.trim K (Poly.neg K y.val)))
      apply Poly.trim_eq_of_coeff_eq K; intro i
      rw [Poly.coeff_sub, Poly.coeff_add, Poly.coeff_trim, Poly.coeff_neg, K.sub_eq_add_neg]
    mul_comm := fun x y => QuotF.ext <| mod_eq_of_dvd_sub K hf_ne ⟨[], fun i => by
      rw [Poly.coeff_sub, Poly.mul_comm K x.val y.val i, K.sub_eq_zero_of_eq rfl]; rfl⟩
    mul_assoc := fun x y z => by
      apply hred_eq
      rcases hsub_red (Poly.mul K x.val y.val) with ⟨q1, hq1⟩
      rcases hsub_red (Poly.mul K y.val z.val) with ⟨q2, hq2⟩
      refine ⟨Poly.sub K (Poly.mul K x.val q2) (Poly.mul K q1 z.val), fun i => ?_⟩
      rw [hsub_mul_l (Poly.mul K x.val q2) (Poly.mul K q1 z.val) f i,
          Poly.coeff_sub, Poly.coeff_sub]
      have h1 : Poly.coeff K (Poly.mul K (Poly.mul K x.val q2) f) i =
                Poly.coeff K (Poly.mul K x.val (Poly.sub K (Poly.mul K y.val z.val) (red (Poly.mul K y.val z.val)).val)) i := by
        rw [Poly.mul_assoc K x.val q2 f i, Poly.mul_congr K (Poly.pEq_refl K x.val) (Poly.pEq_symm K hq2) i]
      have h2 : Poly.coeff K (Poly.mul K (Poly.mul K q1 z.val) f) i =
                Poly.coeff K (Poly.mul K (Poly.sub K (Poly.mul K x.val y.val) (red (Poly.mul K x.val y.val)).val) z.val) i := by
        rw [Poly.mul_assoc K q1 z.val f i, Poly.mul_comm K z.val f |> Poly.mul_congr K (Poly.pEq_refl K q1) |> fun h => h i,
            ← Poly.mul_assoc K q1 f z.val i, Poly.mul_congr_left K z.val (Poly.pEq_symm K hq1) i]
      rw [h1, h2, hmul_sub_r x.val (Poly.mul K y.val z.val) _ i,
          hsub_mul_l (Poly.mul K x.val y.val) _ z.val i,
          Poly.coeff_sub, Poly.coeff_sub, Poly.mul_assoc K x.val y.val z.val i]
      let A := Poly.coeff K (Poly.mul K x.val (Poly.mul K y.val z.val)) i
      let L := Poly.coeff K (Poly.mul K (red (Poly.mul K x.val y.val)).val z.val) i
      let R := Poly.coeff K (Poly.mul K x.val (red (Poly.mul K y.val z.val)).val) i
      change K.sub L R = K.sub (K.sub A R) (K.sub A L)
      simp only [K.sub_eq_add_neg]
      apply K.add_right_cancel (c := K.add R (K.add A (K.neg L)))
      calc K.add (K.add L (K.neg R)) (K.add R (K.add A (K.neg L)))
          = K.add L (K.add (K.neg R) (K.add R (K.add A (K.neg L)))) := K.add_assoc ..
        _ = K.add L (K.add A (K.neg L)) := by rw [← K.add_assoc (K.neg R), K.neg_add_cancel, K.zero_add]
        _ = K.add A (K.add L (K.neg L)) := by rw [← K.add_assoc, K.add_comm L A, K.add_assoc]
        _ = A := by rw [K.add_neg, K.add_zero]
        _ = K.add (K.add A (K.neg R)) R := by rw [K.add_assoc, K.neg_add_cancel, K.add_zero]
        _ = K.add (K.add A (K.neg R)) (K.add (K.neg (K.add A (K.neg L))) (K.add (K.add A (K.neg L)) R)) := by
              rw [← K.add_assoc (K.neg (K.add A (K.neg L))), K.neg_add_cancel, K.zero_add]
        _ = K.add (K.add (K.add A (K.neg R)) (K.neg (K.add A (K.neg L)))) (K.add (K.add A (K.neg L)) R) := (K.add_assoc ..).symm
        _ = K.add (K.add (K.add A (K.neg R)) (K.neg (K.add A (K.neg L)))) (K.add R (K.add A (K.neg L))) := by
              rw [K.add_comm (K.add A (K.neg L)) R]
    one_mul := fun x => by
      show red (Poly.mul K [K.one] x.val) = x
      rw [hred_eq (a := Poly.mul K [K.one] x.val) (b := x.val) ⟨[], fun i => by
        rw [Poly.coeff_sub, Poly.one_mul K x.val i, K.sub_eq_zero_of_eq rfl]; rfl⟩]
      exact hred_self x
    mul_one := fun x => by
      show red (Poly.mul K x.val [K.one]) = x
      rw [hred_eq (a := Poly.mul K x.val [K.one]) (b := x.val) ⟨[], fun i => by
        rw [Poly.coeff_sub, Poly.mul_one K x.val i, K.sub_eq_zero_of_eq rfl]; rfl⟩]
      exact hred_self x
    zero_mul := fun x => QuotF.ext <| by
      have h0 : Poly.trim K (Poly.divMod K (Poly.mul K [] x.val) f).2 = [] := by
        have := hred_self ⟨[], rfl, h0_lt⟩; exact congrArg QuotF.val this
      exact h0
    mul_zero := fun x => QuotF.ext <| by
      have := hred_eq (a := Poly.mul K x.val []) (b := []) ⟨[], fun i => by
        rw [Poly.coeff_sub, Poly.mul_zero_right K x.val i, K.sub_eq_zero_of_eq rfl]; rfl⟩
      rw [congrArg QuotF.val this]; exact congrArg QuotF.val (hred_self ⟨[], rfl, h0_lt⟩)
    mul_add := fun x y z => by
      let sum_yz : QuotF F K f := ⟨Poly.trim K (Poly.add K y.val z.val), Poly.trim_idem K _, by
        have := Poly.trim_len_add_le K y.val z.val; rw [y.htrim, z.htrim] at this
        have := y.hlt; have := z.hlt; omega⟩
      have hsum_eq : red (Poly.mul K x.val sum_yz.val) = red (Poly.add K (red (Poly.mul K x.val y.val)).val (red (Poly.mul K x.val z.val)).val) := by
        apply hred_eq
        rcases hsub_red (Poly.mul K x.val y.val) with ⟨q1, hq1⟩
        rcases hsub_red (Poly.mul K x.val z.val) with ⟨q2, hq2⟩
        refine ⟨Poly.add K q1 q2, fun i => ?_⟩
        have htrim_m : Poly.coeff K (Poly.mul K x.val sum_yz.val) i = Poly.coeff K (Poly.add K (Poly.mul K x.val y.val) (Poly.mul K x.val z.val)) i := by
          rw [Poly.mul_congr K (Poly.pEq_refl K x.val) (Poly.pEq_trim K _) i, Poly.mul_add K x.val y.val z.val i]
        rw [Poly.coeff_sub, htrim_m, Poly.coeff_add, Poly.coeff_add,
            Poly.add_mul K q1 q2 f i, Poly.coeff_add, ← hq1 i, ← hq2 i, Poly.coeff_sub, Poly.coeff_sub]
        let A := Poly.coeff K (Poly.mul K x.val y.val) i
        let B := Poly.coeff K (Poly.mul K x.val z.val) i
        let C := Poly.coeff K (red (Poly.mul K x.val y.val)).val i
        let D := Poly.coeff K (red (Poly.mul K x.val z.val)).val i
        change K.sub (K.add A B) (K.add C D) = K.add (K.sub A C) (K.sub B D)
        simp only [K.sub_eq_add_neg]
        apply K.add_right_cancel (c := K.add C D)
        calc K.add (K.add (K.add A B) (K.neg (K.add C D))) (K.add C D)
            = K.add A B := by rw [K.add_assoc, K.neg_add_cancel, K.add_zero]
          _ = K.add (K.add A (K.add (K.neg C) C)) (K.add B (K.add (K.neg D) D)) := by
                rw [K.neg_add_cancel, K.neg_add_cancel, K.add_zero, K.add_zero]
          _ = K.add (K.add (K.add A (K.neg C)) C) (K.add (K.add B (K.neg D)) D) := by
                rw [← K.add_assoc A, ← K.add_assoc B]
          _ = K.add (K.add A (K.neg C)) (K.add C (K.add (K.add B (K.neg D)) D)) := K.add_assoc ..
          _ = K.add (K.add A (K.neg C)) (K.add (K.add B (K.neg D)) (K.add C D)) := by
                congr 1; rw [← K.add_assoc, K.add_comm C, K.add_assoc]
          _ = K.add (K.add (K.add A (K.neg C)) (K.add B (K.neg D))) (K.add C D) := (K.add_assoc ..).symm
      exact hsum_eq.trans ((hred_eq (a := Poly.add K (red (Poly.mul K x.val y.val)).val (red (Poly.mul K x.val z.val)).val)
          (b := Poly.trim K (Poly.add K (red (Poly.mul K x.val y.val)).val (red (Poly.mul K x.val z.val)).val))
          ⟨[], fun i => by rw [Poly.coeff_sub, Poly.coeff_trim, K.sub_eq_zero_of_eq rfl]; rfl⟩).trans
        (hred_self ⟨Poly.trim K (Poly.add K (red (Poly.mul K x.val y.val)).val (red (Poly.mul K x.val z.val)).val),
          Poly.trim_idem K _, by
          have h := Poly.trim_len_add_le K (red (Poly.mul K x.val y.val)).val (red (Poly.mul K x.val z.val)).val
          have h1 := (red (Poly.mul K x.val y.val)).hlt; have h2 := (red (Poly.mul K x.val z.val)).hlt
          rw [(red (Poly.mul K x.val y.val)).htrim, (red (Poly.mul K x.val z.val)).htrim] at h
          omega⟩))
    add_mul := fun x y z => by
      show red (Poly.mul K (Poly.trim K (Poly.add K x.val y.val)) z.val) = _
      have hcomm : ∀ p q : List F, red (Poly.mul K p q) = red (Poly.mul K q p) := fun p q =>
        hred_eq ⟨[], fun i => by rw [Poly.coeff_sub, Poly.mul_comm K p q i, K.sub_eq_zero_of_eq rfl]; rfl⟩
      rw [hcomm, hred_eq (a := Poly.mul K z.val (Poly.trim K (Poly.add K x.val y.val)))
                         (b := Poly.mul K z.val (Poly.add K x.val y.val))
                         ⟨[], fun i => by rw [Poly.coeff_sub, Poly.mul_congr K (Poly.pEq_refl K z.val) (Poly.pEq_trim K _) i, K.sub_eq_zero_of_eq rfl]; rfl⟩]
      have h_ad := hred_eq (a := Poly.mul K z.val (Poly.add K x.val y.val))
        (b := Poly.add K (red (Poly.mul K x.val z.val)).val (red (Poly.mul K y.val z.val)).val) <| by
        rcases hsub_red (Poly.mul K x.val z.val) with ⟨q1, hq1⟩
        rcases hsub_red (Poly.mul K y.val z.val) with ⟨q2, hq2⟩
        refine ⟨Poly.add K q1 q2, fun i => ?_⟩
        rw [Poly.coeff_sub, Poly.mul_add K z.val x.val y.val i, Poly.coeff_add,
            Poly.mul_comm K z.val x.val i, Poly.mul_comm K z.val y.val i,
            Poly.coeff_add, Poly.add_mul K q1 q2 f i, Poly.coeff_add, ← hq1 i, ← hq2 i,
            Poly.coeff_sub, Poly.coeff_sub]
        let A := Poly.coeff K (Poly.mul K x.val z.val) i
        let B := Poly.coeff K (Poly.mul K y.val z.val) i
        let C := Poly.coeff K (red (Poly.mul K x.val z.val)).val i
        let D := Poly.coeff K (red (Poly.mul K y.val z.val)).val i
        change K.sub (K.add A B) (K.add C D) = K.add (K.sub A C) (K.sub B D)
        simp only [K.sub_eq_add_neg]
        apply K.add_right_cancel (c := K.add C D)
        calc K.add (K.add (K.add A B) (K.neg (K.add C D))) (K.add C D)
            = K.add A B := by rw [K.add_assoc, K.neg_add_cancel, K.add_zero]
          _ = K.add (K.add A (K.add (K.neg C) C)) (K.add B (K.add (K.neg D) D)) := by
                rw [K.neg_add_cancel, K.neg_add_cancel, K.add_zero, K.add_zero]
          _ = K.add (K.add (K.add A (K.neg C)) C) (K.add (K.add B (K.neg D)) D) := by
                rw [← K.add_assoc A, ← K.add_assoc B]
          _ = K.add (K.add A (K.neg C)) (K.add C (K.add (K.add B (K.neg D)) D)) := K.add_assoc ..
          _ = K.add (K.add A (K.neg C)) (K.add (K.add B (K.neg D)) (K.add C D)) := by
                congr 1; rw [← K.add_assoc, K.add_comm C, K.add_assoc]
          _ = K.add (K.add (K.add A (K.neg C)) (K.add B (K.neg D))) (K.add C D) := (K.add_assoc ..).symm
      rw [h_ad]
      exact (hred_eq (a := Poly.add K (red (Poly.mul K x.val z.val)).val (red (Poly.mul K y.val z.val)).val)
          (b := Poly.trim K (Poly.add K (red (Poly.mul K x.val z.val)).val (red (Poly.mul K y.val z.val)).val))
          ⟨[], fun i => by rw [Poly.coeff_sub, Poly.coeff_trim, K.sub_eq_zero_of_eq rfl]; rfl⟩).trans
        (hred_self ⟨Poly.trim K (Poly.add K (red (Poly.mul K x.val z.val)).val (red (Poly.mul K y.val z.val)).val),
          Poly.trim_idem K _, by
          have h := Poly.trim_len_add_le K (red (Poly.mul K x.val z.val)).val (red (Poly.mul K y.val z.val)).val
          have h1 := (red (Poly.mul K x.val z.val)).hlt; have h2 := (red (Poly.mul K y.val z.val)).hlt
          rw [(red (Poly.mul K x.val z.val)).htrim, (red (Poly.mul K y.val z.val)).htrim] at h
          omega⟩)
    mul_inv := fun x hx => by
      have hnd : ¬ Poly.dvd K f x.val := fun ⟨q, hq⟩ => by
        have hq0 : Poly.trim K q = [] := by
          apply Classical.byContradiction; intro hq_ne
          have hlen := Poly.trim_len_mul K q f hq_ne hf_ne
          have hq_pos : 0 < (Poly.trim K q).length := by
            cases h : Poly.trim K q with | nil => exact absurd h hq_ne | cons _ _ => simp
          rw [← (Poly.pEq_iff_trim_eq K).mp hq, x.htrim] at hlen
          have := x.hlt; omega
        apply hx; apply QuotF.ext
        rw [← x.htrim, (Poly.pEq_iff_trim_eq K).mp hq,
            (Poly.pEq_iff_trim_eq K).mp (Poly.mul_congr_left K f (Poly.pEq_symm K (Poly.pEq_trim K q))), hq0]
        rfl
      simp only [hnd, dite_false]
      let u := Classical.choose (Poly.bezout_of_irred_not_dvd K hf hnd)
      have huv := Classical.choose_spec (Poly.bezout_of_irred_not_dvd K hf hnd)
      rcases huv with ⟨v, hbez⟩
      have hred_one : red [K.one] = ⟨[K.one], by simp [Poly.trim, K.one_ne_zero], h1_lt⟩ :=
        hred_self ⟨[K.one], by simp [Poly.trim, K.one_ne_zero], h1_lt⟩
      rw [← hred_one]
      apply hred_eq
      rcases hsub_red u with ⟨q, hq⟩
      refine ⟨Poly.sub K (Poly.neg K v) (Poly.mul K x.val q), fun i => ?_⟩
      rw [hsub_mul_l (Poly.neg K v) (Poly.mul K x.val q) f i, Poly.coeff_sub, Poly.coeff_sub]
      have hbez_i := hbez i; rw [Poly.coeff_add] at hbez_i
      have hneg_v : Poly.coeff K (Poly.mul K (Poly.neg K v) f) i = K.neg (Poly.coeff K (Poly.mul K v f) i) := by
        have h0 : Poly.pEq K (Poly.add K (Poly.mul K (Poly.neg K v) f) (Poly.mul K v f)) [] :=
          Poly.pEq_trans K (Poly.pEq_symm K (Poly.add_mul K (Poly.neg K v) v f)) <|
          Poly.pEq_trans K (Poly.mul_congr_left K f (Poly.pEq_trans K (Poly.add_comm K (Poly.neg K v) v) (Poly.add_neg K v))) fun _ => rfl
        have hj := h0 i; rw [Poly.coeff_add] at hj
        exact (K.neg_of_add_eq_zero (by rw [K.add_comm]; exact hj)).symm
      have hxq : Poly.coeff K (Poly.mul K (Poly.mul K x.val q) f) i =
                 Poly.coeff K (Poly.mul K x.val (Poly.sub K u (red u).val)) i := by
        rw [Poly.mul_assoc K x.val q f i, Poly.mul_congr K (Poly.pEq_refl K x.val) (Poly.pEq_symm K hq) i]
      rw [hneg_v, hxq, hmul_sub_r x.val u (red u).val i, Poly.coeff_sub,
          Poly.mul_comm K x.val u i, ← hbez_i]
      let Xr := Poly.coeff K (Poly.mul K x.val (red u).val) i
      let Xu := Poly.coeff K (Poly.mul K u x.val) i
      let Vf := Poly.coeff K (Poly.mul K v f) i
      change K.sub Xr (K.add Xu Vf) = K.sub (K.neg Vf) (K.sub Xu Xr)
      simp only [K.sub_eq_add_neg]
      apply K.add_right_cancel (c := K.add (K.add Xu Vf) (K.add Xu (K.neg Xr)))
      calc K.add (K.add Xr (K.neg (K.add Xu Vf))) (K.add (K.add Xu Vf) (K.add Xu (K.neg Xr)))
          = K.add Xr (K.add (K.neg (K.add Xu Vf)) (K.add (K.add Xu Vf) (K.add Xu (K.neg Xr)))) := K.add_assoc ..
        _ = K.add Xr (K.add Xu (K.neg Xr)) := by rw [← K.add_assoc (K.neg _), K.neg_add_cancel, K.zero_add]
        _ = K.add Xu (K.add Xr (K.neg Xr)) := by rw [← K.add_assoc, K.add_comm Xr Xu, K.add_assoc]
        _ = Xu := by rw [K.add_neg, K.add_zero]
        _ = K.add (K.add (K.neg Vf) Vf) Xu := by rw [K.neg_add_cancel, K.zero_add]
        _ = K.add (K.neg Vf) (K.add Xu Vf) := by rw [K.add_assoc, K.add_comm Vf Xu]
        _ = K.add (K.neg Vf) (K.add (K.add (K.neg (K.add Xu (K.neg Xr))) (K.add Xu (K.neg Xr))) (K.add Xu Vf)) := by
              rw [K.neg_add_cancel, K.zero_add]
        _ = K.add (K.add (K.neg Vf) (K.neg (K.add Xu (K.neg Xr)))) (K.add (K.add Xu (K.neg Xr)) (K.add Xu Vf)) := by
              rw [K.add_assoc (K.neg (K.add Xu (K.neg Xr))), ← K.add_assoc]
        _ = K.add (K.add (K.neg Vf) (K.neg (K.add Xu (K.neg Xr)))) (K.add (K.add Xu Vf) (K.add Xu (K.neg Xr))) := by
              rw [K.add_comm (K.add Xu (K.neg Xr)) (K.add Xu Vf)] }

end FieldExtensions

/-! ### Section 8: Splitting fields, separability of `X^{p^r} - X`, `GF(p^r)`, and main theorem -/

section GaloisField

structure FieldHom {F1 F2 : Type} (K1 : FinField F1) (K2 : FinField F2) where
  toFun : F1 -> F2
  map_zero : toFun K1.zero = K2.zero
  map_one : toFun K1.one = K2.one
  map_add : ∀ a b, toFun (K1.add a b) = K2.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (K1.mul a b) = K2.mul (toFun a) (toFun b)

namespace FieldHom

variable {F1 F2 F3 : Type} {K1 : FinField F1} {K2 : FinField F2} {K3 : FinField F3}

def id (K : FinField F1) : FieldHom K K :=
  ⟨fun x => x, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def comp (g : FieldHom K2 K3) (f : FieldHom K1 K2) : FieldHom K1 K3 :=
  { toFun := fun x => g.toFun (f.toFun x)
    map_zero := by rw [f.map_zero, g.map_zero]
    map_one := by rw [f.map_one, g.map_one]
    map_add := fun a b => by rw [f.map_add, g.map_add]
    map_mul := fun a b => by rw [f.map_mul, g.map_mul] }

theorem map_neg (f : FieldHom K1 K2) (a : F1) : f.toFun (K1.neg a) = K2.neg (f.toFun a) := by
  have h : K2.add (f.toFun a) (f.toFun (K1.neg a)) = K2.zero := by
    rw [← f.map_add, K1.add_neg, f.map_zero]
  exact (K2.neg_of_add_eq_zero h).symm

theorem map_sub (f : FieldHom K1 K2) (a b : F1) :
    f.toFun (K1.sub a b) = K2.sub (f.toFun a) (f.toFun b) := by
  rw [K1.sub_eq_add_neg, f.map_add, f.map_neg, ← K2.sub_eq_add_neg]

theorem map_ofNat (f : FieldHom K1 K2) (n : Nat) : f.toFun (K1.ofNat n) = K2.ofNat n := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih =>
    change f.toFun (K1.add (K1.ofNat n) K1.one) = K2.add (K2.ofNat n) K2.one
    rw [f.map_add, ih, f.map_one]

theorem map_pow (f : FieldHom K1 K2) (a : F1) (n : Nat) :
    f.toFun (K1.pow a n) = K2.pow (f.toFun a) n := by
  induction n with
  | zero => exact f.map_one
  | succ n ih =>
    change f.toFun (K1.mul (K1.pow a n) a) = K2.mul (K2.pow (f.toFun a) n) (f.toFun a)
    rw [f.map_mul, ih]

theorem map_char (f : FieldHom K1 K2) {p : Nat} (h : K1.ofNat p = K1.zero) :
    K2.ofNat p = K2.zero := by
  rw [← f.map_ofNat p, h, f.map_zero]

theorem inj (f : FieldHom K1 K2) {a b : F1} (h : f.toFun a = f.toFun b) : a = b := by
  by_cases hab : a = b
  · exact hab
  · exfalso
    have hsub : K1.sub a b ≠ K1.zero := fun hz => hab (K1.eq_of_sub_eq_zero hz)
    have hmul := congrArg f.toFun (K1.mul_inv (K1.sub a b) hsub)
    rw [f.map_mul, f.map_sub, h, K2.sub_eq_zero_of_eq rfl, K2.zero_mul, f.map_one] at hmul
    exact K2.one_ne_zero hmul.symm

def mapPoly (f : FieldHom K1 K2) (p : List F1) : List F2 := p.map f.toFun

theorem mapPoly_trim (f : FieldHom K1 K2) (p : List F1) :
    Poly.trim K2 (f.mapPoly p) = f.mapPoly (Poly.trim K1 p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [mapPoly, List.map_cons, Poly.trim]
    rw [show Poly.trim K2 (List.map f.toFun p) = f.mapPoly (Poly.trim K1 p) from ih]
    cases h : Poly.trim K1 p with
    | nil =>
      by_cases ha : a = K1.zero
      · simp [mapPoly, ha, f.map_zero]
      · have hfa : f.toFun a ≠ K2.zero := fun h0 => ha (f.inj (h0.trans f.map_zero.symm))
        simp [mapPoly, ha, hfa]
    | cons b bs => rfl

theorem mapPoly_len_trim (f : FieldHom K1 K2) (p : List F1) :
    (Poly.trim K2 (f.mapPoly p)).length = (Poly.trim K1 p).length := by
  rw [mapPoly_trim, mapPoly, List.length_map]

theorem mapPoly_coeff (f : FieldHom K1 K2) (p : List F1) (i : Nat) :
    Poly.coeff K2 (f.mapPoly p) i = f.toFun (Poly.coeff K1 p i) := by
  induction p generalizing i with
  | nil => exact f.map_zero.symm
  | cons a p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem mapPoly_add (f : FieldHom K1 K2) (p q : List F1) :
    Poly.pEq K2 (f.mapPoly (Poly.add K1 p q)) (Poly.add K2 (f.mapPoly p) (f.mapPoly q)) := fun i => by
  rw [mapPoly_coeff, Poly.coeff_add, f.map_add, Poly.coeff_add, mapPoly_coeff, mapPoly_coeff]

theorem mapPoly_scale (f : FieldHom K1 K2) (c : F1) (p : List F1) :
    f.mapPoly (Poly.scale K1 c p) = Poly.scale K2 (f.toFun c) (f.mapPoly p) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [mapPoly, Poly.scale, f.map_mul]

theorem mapPoly_mul (f : FieldHom K1 K2) (p q : List F1) :
    Poly.pEq K2 (f.mapPoly (Poly.mul K1 p q)) (Poly.mul K2 (f.mapPoly p) (f.mapPoly q)) := by
  induction p with
  | nil => exact Poly.pEq_refl K2 []
  | cons a p ih =>
    intro i
    change Poly.coeff K2 (f.mapPoly (Poly.add K1 (Poly.scale K1 a q) (K1.zero :: Poly.mul K1 p q))) i =
           Poly.coeff K2 (Poly.add K2 (Poly.scale K2 (f.toFun a) (f.mapPoly q)) (K2.zero :: Poly.mul K2 (f.mapPoly p) (f.mapPoly q))) i
    rw [mapPoly_add, Poly.coeff_add, Poly.coeff_add, mapPoly_scale]
    cases i with
    | zero =>
      simp only [Poly.coeff, mapPoly, List.map_cons, f.map_zero]
    | succ i =>
      simp only [Poly.coeff, mapPoly, List.map_cons]
      exact congrArg (K2.add (Poly.coeff K2 (Poly.scale K2 (f.toFun a) (f.mapPoly q)) (i + 1))) (ih i)

theorem mapPoly_eval (f : FieldHom K1 K2) (p : List F1) (x : F1) :
    Poly.eval K2 (f.mapPoly p) (f.toFun x) = f.toFun (Poly.eval K1 p x) := by
  induction p with
  | nil => exact f.map_zero.symm
  | cons a p ih =>
    change K2.add (f.toFun a) (K2.mul (f.toFun x) (Poly.eval K2 (f.mapPoly p) (f.toFun x))) =
           f.toFun (K1.add a (K1.mul x (Poly.eval K1 p x)))
    rw [ih, f.map_add, f.map_mul]

theorem mapPoly_pow (f : FieldHom K1 K2) (p : List F1) (n : Nat) :
    Poly.pEq K2 (f.mapPoly (Poly.pow K1 p n)) (Poly.pow K2 (f.mapPoly p) n) := by
  induction n with
  | zero => intro i; cases i with | zero => exact f.map_one | succ _ => rfl
  | succ n ih =>
    exact Poly.pEq_trans K2 (mapPoly_mul f (Poly.pow K1 p n) p)
      (Poly.mul_congr_left K2 (f.mapPoly p) ih)

theorem mapPoly_X (f : FieldHom K1 K2) : f.mapPoly (Poly.X K1) = Poly.X K2 := by
  simp [mapPoly, Poly.X, f.map_zero, f.map_one]

theorem mapPoly_pEq (f : FieldHom K1 K2) {p q : List F1} (h : Poly.pEq K1 p q) :
    Poly.pEq K2 (f.mapPoly p) (f.mapPoly q) := fun i => by
  rw [mapPoly_coeff, mapPoly_coeff, h i]

theorem mapPoly_sub (f : FieldHom K1 K2) (p q : List F1) :
    Poly.pEq K2 (f.mapPoly (Poly.sub K1 p q)) (Poly.sub K2 (f.mapPoly p) (f.mapPoly q)) := fun i => by
  rw [mapPoly_coeff, Poly.coeff_sub, f.map_sub, Poly.coeff_sub, mapPoly_coeff, mapPoly_coeff]

end FieldHom

/-- Canonical embedding `K -> K[X]/(f)`. -/
noncomputable def quotEmbed {F : Type} (K : FinField F) (f : List F) (hf : Poly.Irred K f) :
    FieldHom K (quotField K f hf) :=
  have h1_lt : 1 < (Poly.trim K f).length := hf.1
  have h0_lt : 0 < (Poly.trim K f).length := by omega
  have hf_ne : Poly.trim K f ≠ [] := fun h => by rw [h] at h0_lt; simp at h0_lt
  let emb (c : F) : QuotF F K f :=
    ⟨Poly.trim K [c], Poly.trim_idem K _, by
      by_cases hc : c = K.zero
      · simp [Poly.trim, hc]; exact h0_lt
      · simp [Poly.trim, hc]; exact h1_lt⟩
  { toFun := emb
    map_zero := QuotF.ext (by simp [emb, Poly.trim, quotField])
    map_one := QuotF.ext (by simp [emb, Poly.trim, K.one_ne_zero, quotField])
    map_add := fun a b => QuotF.ext <| by
      change Poly.trim K [K.add a b] = Poly.trim K (Poly.add K (Poly.trim K [a]) (Poly.trim K [b]))
      apply Poly.trim_eq_of_coeff_eq K; intro i
      rw [Poly.coeff_add, Poly.coeff_trim, Poly.coeff_trim]
      cases i with | zero => rfl | succ _ => exact (K.add_zero K.zero).symm
    map_mul := fun a b => QuotF.ext <| by
      have hdm := Poly.divMod_spec K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f hf_ne
      have heq_mul : Poly.pEq K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) [K.mul a b] := by
        have hm := Poly.mul_congr K (Poly.pEq_trim K [a]) (Poly.pEq_trim K [b])
        intro i; rw [hm i]
        cases i with
        | zero => simp [Poly.mul, Poly.scale, Poly.add, Poly.coeff, K.add_zero]
        | succ _ => simp [Poly.mul, Poly.scale, Poly.add, Poly.coeff, K.add_zero]
      change Poly.trim K [K.mul a b] = Poly.trim K (Poly.divMod K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f).2
      apply Eq.symm
      have hq0 : Poly.trim K (Poly.divMod K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f).1 = [] := by
        apply Classical.byContradiction; intro hq_ne
        have hlen := Poly.trim_len_mul K (Poly.divMod K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f).1 f hq_ne hf_ne
        have hq_pos : 0 < (Poly.trim K (Poly.divMod K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f).1).length := by
          cases h : Poly.trim K (Poly.divMod K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f).1 with | nil => exact absurd h hq_ne | cons _ _ => simp
        have hsub_eq : Poly.pEq K (Poly.mul K (Poly.divMod K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f).1 f)
            (Poly.sub K [K.mul a b] (Poly.divMod K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f).2) := fun i => by
          have := hdm.2 i; rw [heq_mul i, Poly.coeff_add] at this
          rw [Poly.coeff_sub, this, K.sub_add_cancel]
        have hle := Poly.trim_len_sub_le K [K.mul a b] (Poly.divMod K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f).2
        rw [← (Poly.pEq_iff_trim_eq K).mp hsub_eq] at hle
        have hlen1 : (Poly.trim K [K.mul a b]).length <= 1 := by
          by_cases h0 : K.mul a b = K.zero <;> simp [Poly.trim, h0]
        have := hdm.1; omega
      apply Poly.trim_eq_of_coeff_eq K; intro i
      have := hdm.2 i; rw [heq_mul i, Poly.coeff_add] at this
      have hmul0 : Poly.coeff K (Poly.mul K (Poly.divMod K (Poly.mul K (Poly.trim K [a]) (Poly.trim K [b])) f).1 f) i = K.zero := by
        rw [← Poly.mul_congr_left K f (Poly.pEq_trim K _) i, hq0]; rfl
      rw [hmul0, K.zero_add] at this; exact this.symm }

/-- `eval (mapPoly (quotEmbed) p) (X mod f) = p mod f` in `quotField K f hf`. -/
theorem quot_eval_X {F : Type} (K : FinField F) (f : List F) (hf : Poly.Irred K f) (p : List F) :
    let K' := quotField K f hf
    let α : QuotF F K f :=
      ⟨Poly.trim K (Poly.divMod K (Poly.X K) f).2, Poly.trim_idem K _, (Poly.divMod_spec K (Poly.X K) f (fun h => by have := hf.1; rw [h] at this; simp at this)).1⟩
    Poly.eval K' ((quotEmbed K f hf).mapPoly p) α =
    ⟨Poly.trim K (Poly.divMod K p f).2, Poly.trim_idem K _, (Poly.divMod_spec K p f (fun h => by have := hf.1; rw [h] at this; simp at this)).1⟩ := by
  have hf_ne : Poly.trim K f ≠ [] := fun h => by have := hf.1; rw [h] at this; simp at this
  intro K' α
  induction p with
  | nil =>
    apply QuotF.ext
    have hq0 : Poly.trim K (Poly.divMod K [] f).2 = [] := by
      have := Poly.divMod_spec K [] f hf_ne
      change Poly.trim K (Poly.divMod K [] f).2 = Poly.trim K []
      apply Poly.trim_eq_of_coeff_eq K; intro i
      have hmul_zero : Poly.trim K (Poly.divMod K [] f).1 = [] := by
        apply Classical.byContradiction; intro hne
        have hl := Poly.trim_len_mul K (Poly.divMod K [] f).1 f hne hf_ne
        have hp : 0 < (Poly.trim K (Poly.divMod K [] f).1).length := by cases h : Poly.trim K (Poly.divMod K [] f).1 with | nil => exact absurd h hne | cons _ _ => simp
        have hseq : Poly.pEq K (Poly.mul K (Poly.divMod K [] f).1 f) (Poly.neg K (Poly.divMod K [] f).2) := fun j => by
          have h2 := this.2 j; rw [Poly.coeff_add] at h2; rw [Poly.coeff_neg]
          exact (K.neg_of_add_eq_zero (by rw [K.add_comm]; exact h2.symm)).symm
        have hle := Poly.trim_len_sub_le K [] (Poly.divMod K [] f).2
        have hneq : Poly.pEq K (Poly.neg K (Poly.divMod K [] f).2) (Poly.sub K [] (Poly.divMod K [] f).2) := fun j => by
          rw [Poly.coeff_sub, Poly.coeff_neg]; show K.neg _ = K.sub K.zero _; rw [K.sub_eq_add_neg, K.zero_add]
        rw [← (Poly.pEq_iff_trim_eq K).mp hneq, ← (Poly.pEq_iff_trim_eq K).mp hseq] at hle
        have h0 : (Poly.trim K ([] : List F)).length = 0 := rfl
        have := this.1; omega
      have h2 := this.2 i; rw [Poly.coeff_add] at h2
      have hm0 : Poly.coeff K (Poly.mul K (Poly.divMod K [] f).1 f) i = K.zero := by
        rw [← Poly.mul_congr_left K f (Poly.pEq_trim K _) i, hmul_zero]; rfl
      rw [hm0, K.zero_add] at h2; exact h2.symm
    exact hq0.symm
  | cons a p ih =>
    change K'.add ((quotEmbed K f hf).toFun a) (K'.mul α (Poly.eval K' ((quotEmbed K f hf).mapPoly p) α)) = _
    rw [ih]
    apply QuotF.ext
    -- Goal: (K'.add (emb a) (K'.mul α (red p))).val = (red (a :: p)).val
    -- Rewrite LHS as Poly.trim K (divMod _ f).2 using hred_self so mod_eq_of_dvd_sub applies!
    symm
    have hdm_ap := Poly.divMod_spec K (a :: p) f hf_ne
    have hdx := Poly.divMod_spec K (Poly.X K) f hf_ne
    have hdp := Poly.divMod_spec K p f hf_ne
    let qx := (Poly.divMod K (Poly.X K) f).1
    let rx := Poly.trim K (Poly.divMod K (Poly.X K) f).2
    let qp := (Poly.divMod K p f).1
    let rp := Poly.trim K (Poly.divMod K p f).2
    have hstep1 : Poly.dvd K f (Poly.sub K (Poly.add K [a] (Poly.mul K rx rp)) (a :: p)) := by
      -- (a :: p) = [a] + X * p
      have hcons : Poly.pEq K (a :: p) (Poly.add K [a] (Poly.mul K (Poly.X K) p)) := fun i => by
        rw [Poly.coeff_add]
        have hmulX : ∀ j, Poly.coeff K (Poly.mul K (Poly.X K) p) j =
            match j with | 0 => K.zero | j + 1 => Poly.coeff K p j := fun j => by
          change Poly.coeff K (Poly.add K (Poly.scale K K.zero p) (K.zero :: Poly.add K (Poly.scale K K.one p) (K.zero :: Poly.mul K [] p))) j = _
          rw [Poly.coeff_add, Poly.coeff_scale, K.zero_mul, K.zero_add]
          cases j with
          | zero => rfl
          | succ j =>
            show Poly.coeff K (Poly.add K (Poly.scale K K.one p) [K.zero]) j = Poly.coeff K p j
            rw [Poly.coeff_add, Poly.coeff_scale, K.one_mul]
            cases j with | zero => simp [Poly.coeff, K.add_zero] | succ _ => simp [Poly.coeff, K.add_zero]
        rw [hmulX i]
        cases i with
        | zero => simp [Poly.coeff, K.add_zero]
        | succ i => simp [Poly.coeff, K.zero_add]
      have hqx : Poly.pEq K (Poly.sub K (Poly.X K) rx) (Poly.mul K qx f) := fun i => by
        rw [Poly.coeff_sub, Poly.coeff_trim, hdx.2 i, Poly.coeff_add, K.sub_eq_add_neg, K.add_assoc, K.add_neg, K.add_zero]
      have hqp : Poly.pEq K (Poly.sub K p rp) (Poly.mul K qp f) := fun i => by
        rw [Poly.coeff_sub, Poly.coeff_trim, hdp.2 i, Poly.coeff_add, K.sub_eq_add_neg, K.add_assoc, K.add_neg, K.add_zero]
      refine ⟨Poly.neg K (Poly.add K (Poly.mul K qx p) (Poly.mul K rx qp)), fun i => ?_⟩
      -- (a + rx*rp) - (a + X*p) = -(X*p - rx*rp) = -((X-rx)*p + rx*(p-rp)) = -(qx*p + rx*qp)*f
      have hneg_m : ∀ u v : List F, Poly.pEq K (Poly.mul K (Poly.neg K u) v) (Poly.neg K (Poly.mul K u v)) := fun u v => by
        have h0 : Poly.pEq K (Poly.add K (Poly.mul K (Poly.neg K u) v) (Poly.mul K u v)) [] :=
          Poly.pEq_trans K (Poly.pEq_symm K (Poly.add_mul K (Poly.neg K u) u v)) <|
          Poly.pEq_trans K (Poly.mul_congr_left K v (Poly.pEq_trans K (Poly.add_comm K (Poly.neg K u) u) (Poly.add_neg K u))) fun _ => rfl
        intro j; have hj := h0 j; rw [Poly.coeff_add] at hj; rw [Poly.coeff_neg]
        exact (K.neg_of_add_eq_zero (by rw [K.add_comm]; exact hj)).symm
      rw [hneg_m, Poly.coeff_neg, Poly.add_mul K (Poly.mul K qx p) (Poly.mul K rx qp) f i, Poly.coeff_add,
          Poly.mul_assoc K qx p f i, Poly.mul_comm K p f |> Poly.mul_congr K (Poly.pEq_refl K qx) |> fun h => h i,
          ← Poly.mul_assoc K qx f p i, Poly.mul_congr_left K p (Poly.pEq_symm K hqx) i,
          Poly.mul_assoc K rx qp f i, Poly.mul_congr K (Poly.pEq_refl K rx) (Poly.pEq_symm K hqp) i]
      have hsub_l : ∀ u v w : List F, Poly.pEq K (Poly.mul K (Poly.sub K u v) w) (Poly.sub K (Poly.mul K u w) (Poly.mul K v w)) := fun u v w =>
        Poly.pEq_trans K (Poly.add_mul K u (Poly.neg K v) w) (Poly.add_congr K (Poly.pEq_refl K _) (hneg_m v w))
      have hsub_r : ∀ u v w : List F, Poly.pEq K (Poly.mul K u (Poly.sub K v w)) (Poly.sub K (Poly.mul K u v) (Poly.mul K u w)) := fun u v w =>
        Poly.pEq_trans K (Poly.mul_comm K u (Poly.sub K v w)) <|
        Poly.pEq_trans K (hsub_l v w u) (Poly.sub_congr K (Poly.mul_comm K v u) (Poly.mul_comm K w u))
      rw [hsub_l (Poly.X K) rx p i, hsub_r rx p rp i, Poly.coeff_sub, Poly.coeff_sub,
          Poly.coeff_sub, hcons i, Poly.coeff_add, Poly.coeff_add]
      let A := Poly.coeff K [a] i
      let XP := Poly.coeff K (Poly.mul K (Poly.X K) p) i
      let RP := Poly.coeff K (Poly.mul K rx p) i
      let RR := Poly.coeff K (Poly.mul K rx rp) i
      change K.sub (K.add A RR) (K.add A XP) = K.neg (K.add (K.sub XP RP) (K.sub RP RR))
      simp only [K.sub_eq_add_neg]
      apply K.add_right_cancel (c := K.add A XP)
      calc K.add (K.add (K.add A RR) (K.neg (K.add A XP))) (K.add A XP)
          = K.add A RR := by rw [K.add_assoc, K.neg_add_cancel, K.add_zero]
        _ = K.add (K.add (K.neg (K.add (K.add XP (K.neg RP)) (K.add RP (K.neg RR))))
                         (K.add (K.add XP (K.neg RP)) (K.add RP (K.neg RR)))) (K.add A RR) := by
              rw [K.neg_add_cancel, K.zero_add]
        _ = K.add (K.neg (K.add (K.add XP (K.neg RP)) (K.add RP (K.neg RR))))
                  (K.add (K.add (K.add XP (K.neg RP)) (K.add RP (K.neg RR))) (K.add A RR)) := K.add_assoc ..
        _ = K.add (K.neg (K.add (K.add XP (K.neg RP)) (K.add RP (K.neg RR)))) (K.add A XP) := by
              congr 1
              have ht : K.add (K.add XP (K.neg RP)) (K.add RP (K.neg RR)) = K.add XP (K.neg RR) := by
                rw [K.add_assoc, ← K.add_assoc (K.neg RP), K.neg_add_cancel, K.zero_add]
              rw [ht, K.add_comm A RR, ← K.add_assoc, K.add_assoc XP (K.neg RR) RR,
                  K.neg_add_cancel, K.add_zero, K.add_comm]
    -- Also (a :: p) ≡ (K'.add (emb a) (K'.mul α (red p))) mod f
    have hstep2 : Poly.dvd K f (Poly.sub K (Poly.divMod K (a :: p) f).2 (K'.add ((quotEmbed K f hf).toFun a) (K'.mul α ⟨rp, Poly.trim_idem K _, hdp.1⟩)).val) := by
      have hd1 := hstep1
      have hdm_ap := Poly.divMod_spec K (a :: p) f hf_ne
      have hdm_mul := Poly.divMod_spec K (Poly.mul K rx rp) f hf_ne
      rcases hd1 with ⟨q1, hq1⟩
      refine ⟨Poly.sub K (Poly.sub K (Poly.divMod K (Poly.mul K rx rp) f).1 q1) (Poly.divMod K (a :: p) f).1, fun i => ?_⟩
      change _ = _
      have hneg_m : ∀ u v : List F, Poly.pEq K (Poly.mul K (Poly.neg K u) v) (Poly.neg K (Poly.mul K u v)) := fun u v => by
        have h0 : Poly.pEq K (Poly.add K (Poly.mul K (Poly.neg K u) v) (Poly.mul K u v)) [] :=
          Poly.pEq_trans K (Poly.pEq_symm K (Poly.add_mul K (Poly.neg K u) u v)) <|
          Poly.pEq_trans K (Poly.mul_congr_left K v (Poly.pEq_trans K (Poly.add_comm K (Poly.neg K u) u) (Poly.add_neg K u))) fun _ => rfl
        intro j; have hj := h0 j; rw [Poly.coeff_add] at hj; rw [Poly.coeff_neg]
        exact (K.neg_of_add_eq_zero (by rw [K.add_comm]; exact hj)).symm
      have hsub_l : ∀ u v w : List F, Poly.pEq K (Poly.mul K (Poly.sub K u v) w) (Poly.sub K (Poly.mul K u w) (Poly.mul K v w)) := fun u v w =>
        Poly.pEq_trans K (Poly.add_mul K u (Poly.neg K v) w) (Poly.add_congr K (Poly.pEq_refl K _) (hneg_m v w))
      have hsub_l' : Poly.coeff K (Poly.mul K (Poly.sub K (Poly.sub K (Poly.divMod K (Poly.mul K rx rp) f).1 q1) (Poly.divMod K (a :: p) f).1) f) i =
                     K.sub (K.sub (Poly.coeff K (Poly.mul K (Poly.divMod K (Poly.mul K rx rp) f).1 f) i)
                                  (Poly.coeff K (Poly.mul K q1 f) i))
                           (Poly.coeff K (Poly.mul K (Poly.divMod K (a :: p) f).1 f) i) := by
        rw [hsub_l _ _ f i, Poly.coeff_sub, hsub_l _ _ f i, Poly.coeff_sub]
      rw [hsub_l', ← hq1 i, Poly.coeff_sub]
      change K.sub (Poly.coeff K (Poly.divMod K (a :: p) f).2 i)
                 (Poly.coeff K (Poly.trim K (Poly.add K (Poly.trim K [a]) (Poly.trim K (Poly.divMod K (Poly.mul K rx rp) f).2))) i) = _
      rw [Poly.coeff_trim, Poly.coeff_add, Poly.coeff_trim, Poly.coeff_trim, Poly.coeff_sub, Poly.coeff_add]
      have hap_i := hdm_ap.2 i; rw [Poly.coeff_add] at hap_i
      have hmul_i := hdm_mul.2 i; rw [Poly.coeff_add] at hmul_i
      rw [hap_i, hmul_i]
      let A := Poly.coeff K [a] i
      let M := Poly.coeff K (Poly.mul K rx rp) i
      let Qm := Poly.coeff K (Poly.mul K (Poly.divMod K (Poly.mul K rx rp) f).1 f) i
      let Rm := Poly.coeff K (Poly.divMod K (Poly.mul K rx rp) f).2 i
      let Qa := Poly.coeff K (Poly.mul K (Poly.divMod K (a :: p) f).1 f) i
      let Ra := Poly.coeff K (Poly.divMod K (a :: p) f).2 i
      change K.sub Ra (K.add A Rm) = K.sub (K.sub Qm (K.sub (K.add A (K.add Qm Rm)) (K.add Qa Ra))) Qa
      simp only [K.sub_eq_add_neg]
      apply K.add_right_cancel (c := K.add (K.add Qa (K.add A (K.add Qm Rm))) (K.add A Rm))
      have hL : K.add (K.add Ra (K.neg (K.add A Rm))) (K.add (K.add Qa (K.add A (K.add Qm Rm))) (K.add A Rm)) =
                K.add (K.add Qa Ra) (K.add A (K.add Qm Rm)) := by
        calc K.add (K.add Ra (K.neg (K.add A Rm))) (K.add (K.add Qa (K.add A (K.add Qm Rm))) (K.add A Rm))
            = K.add (K.add Ra (K.neg (K.add A Rm))) (K.add (K.add A Rm) (K.add Qa (K.add A (K.add Qm Rm)))) := by
                rw [K.add_comm (K.add Qa (K.add A (K.add Qm Rm)))]
          _ = K.add Ra (K.add (K.neg (K.add A Rm)) (K.add (K.add A Rm) (K.add Qa (K.add A (K.add Qm Rm))))) := K.add_assoc ..
          _ = K.add Ra (K.add Qa (K.add A (K.add Qm Rm))) := by rw [← K.add_assoc (K.neg _), K.neg_add_cancel, K.zero_add]
          _ = K.add (K.add Qa Ra) (K.add A (K.add Qm Rm)) := by rw [← K.add_assoc, K.add_comm Ra Qa]
      have hR : K.add (K.add (K.add Qm (K.neg (K.add (K.add A (K.add Qm Rm)) (K.neg (K.add Qa Ra))))) (K.neg Qa))
                      (K.add (K.add Qa (K.add A (K.add Qm Rm))) (K.add A Rm)) =
                K.add (K.add Qa Ra) (K.add A (K.add Qm Rm)) := by
        let S := K.add A (K.add Qm Rm)
        let T := K.add Qa Ra
        change K.add (K.add (K.add Qm (K.neg (K.add S (K.neg T)))) (K.neg Qa)) (K.add (K.add Qa S) (K.add A Rm)) = K.add T S
        calc K.add (K.add (K.add Qm (K.neg (K.add S (K.neg T)))) (K.neg Qa)) (K.add (K.add Qa S) (K.add A Rm))
            = K.add (K.add Qm (K.neg (K.add S (K.neg T)))) (K.add (K.neg Qa) (K.add (K.add Qa S) (K.add A Rm))) := K.add_assoc ..
          _ = K.add (K.add Qm (K.neg (K.add S (K.neg T)))) (K.add S (K.add A Rm)) := by
                rw [← K.add_assoc (K.neg Qa), ← K.add_assoc (K.neg Qa), K.neg_add_cancel, K.zero_add]
          _ = K.add (K.neg (K.add S (K.neg T))) (K.add Qm (K.add S (K.add A Rm))) := by
                rw [K.add_comm Qm, K.add_assoc]
          _ = K.add (K.neg (K.add S (K.neg T))) (K.add S (K.add Qm (K.add A Rm))) := by
                congr 1; rw [← K.add_assoc, K.add_comm Qm S, K.add_assoc]
          _ = K.add (K.neg (K.add S (K.neg T))) (K.add (K.add S (K.neg T)) (K.add T S)) := by
                have hSA : K.add Qm (K.add A Rm) = S := by
                  change K.add Qm (K.add A Rm) = K.add A (K.add Qm Rm)
                  rw [← K.add_assoc, K.add_comm Qm A, K.add_assoc]
                rw [hSA]
                congr 1
                rw [K.add_assoc S (K.neg T), ← K.add_assoc (K.neg T) T, K.neg_add_cancel, K.zero_add]
          _ = K.add T S := by rw [← K.add_assoc (K.neg _), K.neg_add_cancel, K.zero_add]
      rw [hL, hR]
    have hself_sum : (K'.add ((quotEmbed K f hf).toFun a) (K'.mul α ⟨rp, Poly.trim_idem K _, hdp.1⟩)).val =
        Poly.trim K (Poly.divMod K (K'.add ((quotEmbed K f hf).toFun a) (K'.mul α ⟨rp, Poly.trim_idem K _, hdp.1⟩)).val f).2 := by
      have hdm_s := Poly.divMod_spec K (K'.add ((quotEmbed K f hf).toFun a) (K'.mul α ⟨rp, Poly.trim_idem K _, hdp.1⟩)).val f hf_ne
      let s := (K'.add ((quotEmbed K f hf).toFun a) (K'.mul α ⟨rp, Poly.trim_idem K _, hdp.1⟩))
      symm
      have heq_r : Poly.trim K (Poly.divMod K s.val f).2 = Poly.trim K s.val := by
        apply Poly.trim_eq_of_coeff_eq K
        have hq0 : Poly.trim K (Poly.divMod K s.val f).1 = [] := by
          apply Classical.byContradiction; intro hq_ne
          have hlen := Poly.trim_len_mul K (Poly.divMod K s.val f).1 f hq_ne hf_ne
          have hq_pos : 0 < (Poly.trim K (Poly.divMod K s.val f).1).length := by
            cases h : Poly.trim K (Poly.divMod K s.val f).1 with | nil => exact absurd h hq_ne | cons _ _ => simp
          have hsub_eq : Poly.pEq K (Poly.mul K (Poly.divMod K s.val f).1 f) (Poly.sub K s.val (Poly.divMod K s.val f).2) := fun i => by
            have := hdm_s.2 i; rw [Poly.coeff_add] at this
            rw [Poly.coeff_sub, this, K.sub_add_cancel]
          have hle := Poly.trim_len_sub_le K s.val (Poly.divMod K s.val f).2
          rw [← (Poly.pEq_iff_trim_eq K).mp hsub_eq, s.htrim] at hle
          have hs_lt : s.val.length < (Poly.trim K f).length := s.hlt
          have hd_lt : (Poly.trim K (Poly.divMod K s.val f).2).length < (Poly.trim K f).length := hdm_s.1
          omega
        intro i
        have := hdm_s.2 i; rw [Poly.coeff_add] at this
        have hmul0 : Poly.coeff K (Poly.mul K (Poly.divMod K s.val f).1 f) i = K.zero := by
          rw [← Poly.mul_congr_left K f (Poly.pEq_trim K _) i, hq0]; rfl
        rw [hmul0, K.zero_add] at this
        exact this.symm
      rw [heq_r, s.htrim]
    rw [hself_sum]
    have hstep2' : Poly.dvd K f (Poly.sub K (Poly.divMod K (a :: p) f).2 (K'.add ((quotEmbed K f hf).toFun a) (K'.mul α ⟨rp, Poly.trim_idem K _, hdp.1⟩)).val) := hstep2
    have hmod_ap := mod_eq_of_dvd_sub K hf_ne hstep2'
    have hap_self : Poly.trim K (Poly.divMod K (Poly.divMod K (a :: p) f).2 f).2 = Poly.trim K (Poly.divMod K (a :: p) f).2 := by
      let r_ap : QuotF F K f := ⟨Poly.trim K (Poly.divMod K (a :: p) f).2, Poly.trim_idem K _, hdm_ap.1⟩
      have hdm_r := Poly.divMod_spec K r_ap.val f hf_ne
      have hq0 : Poly.trim K (Poly.divMod K r_ap.val f).1 = [] := by
        apply Classical.byContradiction; intro hq_ne
        have hlen := Poly.trim_len_mul K (Poly.divMod K r_ap.val f).1 f hq_ne hf_ne
        have hq_pos : 0 < (Poly.trim K (Poly.divMod K r_ap.val f).1).length := by
          cases h : Poly.trim K (Poly.divMod K r_ap.val f).1 with | nil => exact absurd h hq_ne | cons _ _ => simp
        have hsub_eq : Poly.pEq K (Poly.mul K (Poly.divMod K r_ap.val f).1 f) (Poly.sub K r_ap.val (Poly.divMod K r_ap.val f).2) := fun i => by
          have := hdm_r.2 i; rw [Poly.coeff_add] at this
          rw [Poly.coeff_sub, this, K.sub_add_cancel]
        have hle := Poly.trim_len_sub_le K r_ap.val (Poly.divMod K r_ap.val f).2
        rw [← (Poly.pEq_iff_trim_eq K).mp hsub_eq, r_ap.htrim] at hle
        have := r_ap.hlt; have := hdm_r.1; omega
      have hdiv_r : Poly.dvd K f (Poly.sub K (Poly.divMod K (a :: p) f).2 r_ap.val) :=
        ⟨[], fun i => by rw [Poly.coeff_sub, Poly.coeff_trim, K.sub_eq_zero_of_eq rfl]; rfl⟩
      rw [mod_eq_of_dvd_sub K hf_ne hdiv_r]
      have htmp : Poly.trim K (Poly.divMod K r_ap.val f).2 = Poly.trim K r_ap.val := by
        apply Poly.trim_eq_of_coeff_eq K; intro i
        have := hdm_r.2 i; rw [Poly.coeff_add] at this
        have hm0 : Poly.coeff K (Poly.mul K (Poly.divMod K r_ap.val f).1 f) i = K.zero := by
          rw [← Poly.mul_congr_left K f (Poly.pEq_trim K _) i, hq0]; rfl
        rw [hm0, K.zero_add] at this; exact this.symm
      rw [htmp, r_ap.htrim]
    exact hap_self.symm.trans hmod_ap

/-- **Factor Theorem:** if `eval K g r = 0`, then `(X - r)` divides `g`. -/
theorem factor_theorem {F : Type} (K : FinField F) (g : List F) (r : F)
    (hr : Poly.eval K g r = K.zero) :
    ∃ q : List F, Poly.pEq K g (Poly.mul K q [K.neg r, K.one]) := by
  let lin : List F := [K.neg r, K.one]
  have hlin_trim : Poly.trim K lin = lin := by
    simp [lin, Poly.trim, K.one_ne_zero]
  have hlin_ne : Poly.trim K lin ≠ [] := by rw [hlin_trim]; simp [lin]
  have hdm := Poly.divMod_spec K g lin hlin_ne
  have hr_len : (Poly.trim K (Poly.divMod K g lin).2).length <= 1 := by
    have hlt := hdm.1
    rw [hlin_trim] at hlt
    change (Poly.trim K (Poly.divMod K g lin).2).length < 2 at hlt
    omega
  let c := Poly.coeff K (Poly.trim K (Poly.divMod K g lin).2) 0
  have hrem_eq : Poly.pEq K (Poly.divMod K g lin).2 [c] := fun i => by
    rw [← Poly.coeff_trim K _ i]
    cases i with
    | zero => rfl
    | succ i => rw [Poly.coeff_eq_zero_of_ge_trim K (by rw [Poly.trim_idem]; omega)]; rfl
  have heval_lin : Poly.eval K lin r = K.zero := by
    simp [lin, Poly.eval, K.mul_zero, K.add_zero, K.mul_one, K.neg_add_cancel]
  have heval_eq : ∀ p q : List F, Poly.pEq K p q -> Poly.eval K p r = Poly.eval K q r := fun p q h => by
    rw [← Poly.eval_trim K p r, ← Poly.eval_trim K q r, (Poly.pEq_iff_trim_eq K).mp h]
  have hc0 : c = K.zero := by
    have h0 : K.zero = Poly.eval K (Poly.add K (Poly.mul K (Poly.divMod K g lin).1 lin) (Poly.divMod K g lin).2) r := by
      rw [← hr]; exact heval_eq g _ hdm.2
    rw [Poly.eval_add, Poly.eval_mul, heval_lin, K.mul_zero, K.zero_add,
        heval_eq _ [c] hrem_eq] at h0
    simpa [Poly.eval, K.mul_zero, K.add_zero] using h0.symm
  refine ⟨(Poly.divMod K g lin).1, ?_⟩
  intro i
  rw [hdm.2 i, Poly.coeff_add, hrem_eq i, hc0]
  cases i with
  | zero => exact K.add_zero _
  | succ _ => exact K.add_zero _

/-- Product of linear factors `∏_{c ∈ cs} (X - c)`. -/
def prodLinear {F : Type} (K : FinField F) : List F -> List F
  | [] => [K.one]
  | c :: cs => Poly.mul K [K.neg c, K.one] (prodLinear K cs)

/-- A nonzero polynomial `g` splits completely over `K`. -/
def Splits {F : Type} (K : FinField F) (g : List F) : Prop :=
  ∃ (u : F) (cs : List F), u ≠ K.zero ∧ Poly.pEq K g (Poly.scale K u (prodLinear K cs))

theorem prodLinear_len {F : Type} (K : FinField F) (cs : List F) :
    (Poly.trim K (prodLinear K cs)).length = cs.length + 1 := by
  induction cs with
  | nil => simp [prodLinear, Poly.trim, K.one_ne_zero]
  | cons c cs ih =>
    have hlin : (Poly.trim K [K.neg c, K.one]).length = 2 := by
      simp [Poly.trim, K.one_ne_zero]
    have hlin_ne : Poly.trim K [K.neg c, K.one] ≠ [] := by
      intro h; rw [h] at hlin; simp at hlin
    have hcs_ne : Poly.trim K (prodLinear K cs) ≠ [] := by
      intro h; rw [h] at ih; simp at ih
    have hm := Poly.trim_len_mul K [K.neg c, K.one] (prodLinear K cs) hlin_ne hcs_ne
    rw [hlin, ih] at hm
    show (Poly.trim K (Poly.mul K [K.neg c, K.one] (prodLinear K cs))).length = cs.length + 2
    omega

theorem mapPoly_prodLinear {F1 F2 : Type} {K1 : FinField F1} {K2 : FinField F2}
    (f : FieldHom K1 K2) (cs : List F1) :
    Poly.pEq K2 (f.mapPoly (prodLinear K1 cs)) (prodLinear K2 (cs.map f.toFun)) := by
  induction cs with
  | nil => intro i; cases i with | zero => exact f.map_one | succ _ => rfl
  | cons c cs ih =>
    exact Poly.pEq_trans K2 (f.mapPoly_mul [K1.neg c, K1.one] (prodLinear K1 cs)) <|
      Poly.mul_congr K2
        (fun i => by cases i with | zero => exact f.map_neg c | succ i => cases i with | zero => exact f.map_one | succ _ => rfl)
        ih

/-- **Existence of splitting field** for any nonzero polynomial `g` over any finite field `K`. -/
theorem exists_splitting_field {F : Type} (K : FinField F) (g : List F) (hg : Poly.trim K g ≠ []) :
    ∃ (E : Type) (KE : FinField E) (phi : FieldHom K KE), Splits KE (phi.mapPoly g) := by
  have hstrong : ∀ n : Nat, ∀ (F0 : Type) (K0 : FinField F0) (p : List F0),
      (Poly.trim K0 p).length = n -> Poly.trim K0 p ≠ [] ->
      ∃ (E : Type) (KE : FinField E) (phi : FieldHom K0 KE), Splits KE (phi.mapPoly p) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro F0 K0 p hlen hne
      by_cases h1 : n <= 1
      · -- Constant nonzero polynomial: already splits!
        have hn1 : n = 1 := by
          have : 0 < (Poly.trim K0 p).length := by cases h : Poly.trim K0 p with | nil => exact absurd h hne | cons _ _ => simp
          omega
        let c := Poly.coeff K0 (Poly.trim K0 p) 0
        have hc_nz : c ≠ K0.zero := by
          have hld := Poly.trim_cons_lead_ne_zero K0 hne
          rw [Poly.lead_eq_coeff_last K0 hne, hlen, hn1] at hld
          simpa [c, Poly.coeff_trim] using hld
        refine ⟨F0, K0, FieldHom.id K0, c, [], hc_nz, fun i => ?_⟩
        rw [show (FieldHom.id K0).mapPoly p = p by simp [FieldHom.mapPoly, FieldHom.id],
            ← Poly.coeff_trim K0 p i]
        cases i with
        | zero => simp [prodLinear, Poly.scale, Poly.coeff, c, K0.mul_one]
        | succ i =>
          have : (Poly.trim K0 p).length <= i + 1 := by omega
          rw [Poly.coeff_eq_zero_of_ge_trim K0 (by rw [Poly.trim_idem]; exact this)]
          simp [prodLinear, Poly.scale, Poly.coeff]
      · -- Degree >= 1: take an irreducible factor f of p, adjoin a root alpha in K1 = K0[X]/(f)
        have h2 : 2 <= (Poly.trim K0 p).length := by omega
        rcases Poly.exists_irred_factor K0 p h2 with ⟨f, hf_irr, ⟨q_div, hq_div⟩⟩
        let K1 := quotField K0 f hf_irr
        let emb := quotEmbed K0 f hf_irr
        have hf_ne : Poly.trim K0 f ≠ [] := fun h => by have := hf_irr.1; rw [h] at this; simp at this
        let α : QuotF F0 K0 f :=
          ⟨Poly.trim K0 (Poly.divMod K0 (Poly.X K0) f).2, Poly.trim_idem K0 _, (Poly.divMod_spec K0 (Poly.X K0) f hf_ne).1⟩
        have hroot_f : Poly.eval K1 (emb.mapPoly f) α = K1.zero := by
          rw [quot_eval_X K0 f hf_irr f]
          apply QuotF.ext
          change Poly.trim K0 (Poly.divMod K0 f f).2 = Poly.trim K0 []
          have := mod_eq_of_dvd_sub K0 hf_ne (a := f) (b := []) ⟨[K0.one], fun i => by
            rw [Poly.coeff_sub, Poly.one_mul K0 f i]; show K0.sub _ K0.zero = _; rw [K0.sub_eq_add_neg, K0.neg_zero, K0.add_zero]⟩
          rw [this]
          have hdm0 := Poly.divMod_spec K0 [] f hf_ne
          have hq0 : Poly.trim K0 (Poly.divMod K0 [] f).1 = [] := by
            apply Classical.byContradiction; intro hne0
            have hl := Poly.trim_len_mul K0 (Poly.divMod K0 [] f).1 f hne0 hf_ne
            have hp : 0 < (Poly.trim K0 (Poly.divMod K0 [] f).1).length := by cases h : Poly.trim K0 (Poly.divMod K0 [] f).1 with | nil => exact absurd h hne0 | cons _ _ => simp
            have hseq : Poly.pEq K0 (Poly.mul K0 (Poly.divMod K0 [] f).1 f) (Poly.neg K0 (Poly.divMod K0 [] f).2) := fun j => by
              have h2' := hdm0.2 j; rw [Poly.coeff_add] at h2'; rw [Poly.coeff_neg]
              exact (K0.neg_of_add_eq_zero (by rw [K0.add_comm]; exact h2'.symm)).symm
            have hle := Poly.trim_len_sub_le K0 [] (Poly.divMod K0 [] f).2
            have hneq : Poly.pEq K0 (Poly.neg K0 (Poly.divMod K0 [] f).2) (Poly.sub K0 [] (Poly.divMod K0 [] f).2) := fun j => by
              rw [Poly.coeff_sub, Poly.coeff_neg]; show K0.neg _ = K0.sub K0.zero _; rw [K0.sub_eq_add_neg, K0.zero_add]
            rw [← (Poly.pEq_iff_trim_eq K0).mp hneq, ← (Poly.pEq_iff_trim_eq K0).mp hseq] at hle
            have h0 : (Poly.trim K0 ([] : List F0)).length = 0 := rfl
            have := hdm0.1; omega
          apply Poly.trim_eq_of_coeff_eq K0; intro i
          have h2' := hdm0.2 i; rw [Poly.coeff_add] at h2'
          have hm0 : Poly.coeff K0 (Poly.mul K0 (Poly.divMod K0 [] f).1 f) i = K0.zero := by
            rw [← Poly.mul_congr_left K0 f (Poly.pEq_trim K0 _) i, hq0]; rfl
          rw [hm0, K0.zero_add] at h2'; exact h2'.symm
        have hroot_p : Poly.eval K1 (emb.mapPoly p) α = K1.zero := by
          have hp_eq := emb.mapPoly_pEq hq_div
          rw [← Poly.eval_trim K1 _ α, (Poly.pEq_iff_trim_eq K1).mp hp_eq, Poly.eval_trim,
              ← Poly.eval_trim K1 _ α, (Poly.pEq_iff_trim_eq K1).mp (emb.mapPoly_mul q_div f), Poly.eval_trim,
              Poly.eval_mul, hroot_f, K1.mul_zero]
        rcases factor_theorem K1 (emb.mapPoly p) α hroot_p with ⟨p1, hp1⟩
        have hlin_len : (Poly.trim K1 [K1.neg α, K1.one]).length = 2 := by
          simp [Poly.trim, K1.one_ne_zero]
        have hlin_ne : Poly.trim K1 [K1.neg α, K1.one] ≠ [] := fun h => by rw [h] at hlin_len; simp at hlin_len
        have hp_len1 : (Poly.trim K1 (emb.mapPoly p)).length = n := by
          rw [emb.mapPoly_len_trim, hlen]
        have hp1_ne : Poly.trim K1 p1 ≠ [] := by
          intro h0
          have hm := Poly.mul_congr_left K1 [K1.neg α, K1.one] (Poly.pEq_symm K1 (Poly.pEq_trim K1 p1))
          rw [h0] at hm
          have hzero := (Poly.pEq_iff_trim_eq K1).mp (Poly.pEq_trans K1 hp1 hm)
          have h0_len : (Poly.trim K1 (Poly.mul K1 [] [K1.neg α, K1.one])).length = 0 := rfl
          rw [hzero, h0_len] at hp_len1; omega
        have hmul_len := Poly.trim_len_mul K1 p1 [K1.neg α, K1.one] hp1_ne hlin_ne
        rw [← (Poly.pEq_iff_trim_eq K1).mp hp1, hp_len1, hlin_len] at hmul_len
        rcases ih (Poly.trim K1 p1).length (by omega) (QuotF F0 K0 f) K1 p1 rfl hp1_ne with
          ⟨E, KE, psi, u, cs, hu_nz, hcs_eq⟩
        refine ⟨E, KE, psi.comp emb, u, psi.toFun α :: cs, hu_nz, ?_⟩
        have hcomp_eq : (psi.comp emb).mapPoly p = psi.mapPoly (emb.mapPoly p) := by
          simp [FieldHom.mapPoly, FieldHom.comp, List.map_map]
        rw [hcomp_eq]
        exact Poly.pEq_trans KE (psi.mapPoly_pEq hp1) <|
          Poly.pEq_trans KE (psi.mapPoly_mul p1 [K1.neg α, K1.one]) <|
          Poly.pEq_trans KE (Poly.mul_congr KE hcs_eq fun i => by
            cases i with
            | zero => exact psi.map_neg α
            | succ i => cases i with | zero => exact psi.map_one | succ _ => rfl) <|
          Poly.pEq_trans KE (Poly.mul_comm KE (Poly.scale KE u (prodLinear KE cs)) [KE.neg (psi.toFun α), KE.one]) <|
          Poly.pEq_trans KE (Poly.mul_comm KE [KE.neg (psi.toFun α), KE.one] (Poly.scale KE u (prodLinear KE cs))) <|
          Poly.pEq_trans KE (Poly.scale_mul_left KE u (prodLinear KE cs) [KE.neg (psi.toFun α), KE.one]) <|
          fun i => by
            rw [Poly.coeff_scale, Poly.coeff_scale]
            exact congrArg (KE.mul u) (Poly.mul_comm KE (prodLinear KE cs) [KE.neg (psi.toFun α), KE.one] i)
  exact hstrong (Poly.trim K g).length F K g rfl hg

/-- Formal derivative product rule (evaluated at any point `x`). -/
theorem eval_deriv_add {F : Type} (K : FinField F) (p q : List F) (x : F) :
    Poly.eval K (Poly.deriv K (Poly.add K p q)) x =
    K.add (Poly.eval K (Poly.deriv K p) x) (Poly.eval K (Poly.deriv K q) x) := by
  have haux : ∀ n (a b : List F),
      Poly.eval K (Poly.derivAux K n (Poly.add K a b)) x =
      K.add (Poly.eval K (Poly.derivAux K n a) x) (Poly.eval K (Poly.derivAux K n b) x) := by
    intro n a
    induction a generalizing n with
    | nil => intro b; simp [Poly.add, Poly.derivAux, Poly.eval, K.zero_add]
    | cons u a ih =>
      intro b
      cases b with
      | nil => simp [Poly.add, Poly.derivAux, Poly.eval, K.add_zero]
      | cons v b =>
        simp only [Poly.add, Poly.derivAux, Poly.eval, ih (n + 1) b, K.mul_add]
        calc K.add (K.add (K.mul (K.ofNat n) u) (K.mul (K.ofNat n) v))
                   (K.add (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) a) x))
                          (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) b) x)))
            = K.add (K.mul (K.ofNat n) u) (K.add (K.mul (K.ofNat n) v)
                (K.add (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) a) x))
                       (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) b) x)))) := K.add_assoc ..
          _ = K.add (K.mul (K.ofNat n) u) (K.add (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) a) x))
                (K.add (K.mul (K.ofNat n) v) (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) b) x)))) := by
                  congr 1; rw [← K.add_assoc, K.add_comm (K.mul (K.ofNat n) v), K.add_assoc]
          _ = _ := (K.add_assoc ..).symm
  cases p with
  | nil => simp [Poly.add, Poly.deriv, Poly.eval, K.zero_add]
  | cons u p =>
    cases q with
    | nil => simp [Poly.add, Poly.deriv, Poly.eval, K.add_zero]
    | cons v q => exact haux 1 p q

theorem eval_deriv_scale {F : Type} (K : FinField F) (c : F) (p : List F) (x : F) :
    Poly.eval K (Poly.deriv K (Poly.scale K c p)) x =
    K.mul c (Poly.eval K (Poly.deriv K p) x) := by
  have haux : ∀ n (a : List F),
      Poly.eval K (Poly.derivAux K n (Poly.scale K c a)) x =
      K.mul c (Poly.eval K (Poly.derivAux K n a) x) := by
    intro n a
    induction a generalizing n with
    | nil => simp [Poly.scale, Poly.derivAux, Poly.eval, K.mul_zero]
    | cons u a ih =>
      change K.add (K.mul (K.ofNat n) (K.mul c u)) (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) (Poly.scale K c a)) x)) =
             K.mul c (K.add (K.mul (K.ofNat n) u) (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) a) x)))
      rw [ih (n + 1), K.mul_add]
      congr 1
      · rw [← K.mul_assoc, K.mul_comm (K.ofNat n) c, K.mul_assoc]
      · rw [← K.mul_assoc, K.mul_comm x c, K.mul_assoc]
  cases p with
  | nil => simp [Poly.scale, Poly.deriv, Poly.eval, K.mul_zero]
  | cons u p =>
    show Poly.eval K (Poly.derivAux K 1 (Poly.scale K c p)) x = K.mul c (Poly.eval K (Poly.derivAux K 1 p) x)
    exact haux 1 p

theorem eval_deriv_pEq {F : Type} (K : FinField F) {p q : List F} (h : Poly.pEq K p q) (x : F) :
    Poly.eval K (Poly.deriv K p) x = Poly.eval K (Poly.deriv K q) x := by
  have hcoeff : ∀ i, Poly.coeff K (Poly.deriv K p) i = Poly.coeff K (Poly.deriv K q) i := by
    have haux : ∀ n (a b : List F) i, (∀ j, Poly.coeff K a j = Poly.coeff K b j) ->
        Poly.coeff K (Poly.derivAux K n a) i = Poly.coeff K (Poly.derivAux K n b) i := by
      intro n a
      induction a generalizing n with
      | nil =>
        intro b i hab
        induction b generalizing n i with
        | nil => rfl
        | cons v b ihb =>
          have hv : v = K.zero := (hab 0).symm
          cases i with
          | zero => simp [Poly.derivAux, Poly.coeff, hv, K.mul_zero]
          | succ i => exact ihb (n + 1) i (fun j => hab (j + 1))
      | cons u a iha =>
        intro b i hab
        cases b with
        | nil =>
          have hu : u = K.zero := hab 0
          cases i with
          | zero => simp [Poly.derivAux, Poly.coeff, hu, K.mul_zero]
          | succ i => exact iha (n + 1) [] i (fun j => hab (j + 1))
        | cons v b =>
          cases i with
          | zero =>
            change K.mul (K.ofNat n) u = K.mul (K.ofNat n) v
            exact congrArg (K.mul (K.ofNat n)) (hab 0)
          | succ i => exact iha (n + 1) b i (fun j => hab (j + 1))
    intro i
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons _ q => exact haux 1 [] q i (fun j => h (j + 1))
    | cons _ p =>
      cases q with
      | nil => exact haux 1 p [] i (fun j => h (j + 1))
      | cons _ q => exact haux 1 p q i (fun j => h (j + 1))
  rw [← Poly.eval_trim K (Poly.deriv K p) x, ← Poly.eval_trim K (Poly.deriv K q) x,
      (Poly.pEq_iff_trim_eq K).mp hcoeff]

theorem eval_deriv_mul {F : Type} (K : FinField F) (p q : List F) (x : F) :
    Poly.eval K (Poly.deriv K (Poly.mul K p q)) x =
    K.add (K.mul (Poly.eval K (Poly.deriv K p) x) (Poly.eval K q x))
          (K.mul (Poly.eval K p x) (Poly.eval K (Poly.deriv K q) x)) := by
  have hshift : ∀ a : List F, Poly.eval K (Poly.deriv K (K.zero :: a)) x =
      K.add (Poly.eval K a x) (K.mul x (Poly.eval K (Poly.deriv K a) x)) := by
    intro a
    have haux : ∀ n (l : List F),
        Poly.eval K (Poly.derivAux K (n + 1) l) x =
        K.add (Poly.eval K l x) (Poly.eval K (Poly.derivAux K n l) x) := by
      intro n l
      induction l generalizing n with
      | nil => simp [Poly.derivAux, Poly.eval, K.add_zero]
      | cons u l ih =>
        simp only [Poly.derivAux, Poly.eval, ih (n + 1), FinField.ofNat, K.add_mul, K.one_mul, K.mul_add]
        calc K.add (K.add (K.mul (K.ofNat n) u) u) (K.add (K.mul x (Poly.eval K l x)) (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) l) x)))
            = K.add u (K.add (K.mul (K.ofNat n) u) (K.add (K.mul x (Poly.eval K l x)) (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) l) x)))) := by
                rw [K.add_comm (K.mul (K.ofNat n) u) u, K.add_assoc]
          _ = K.add u (K.add (K.mul x (Poly.eval K l x)) (K.add (K.mul (K.ofNat n) u) (K.mul x (Poly.eval K (Poly.derivAux K (n + 1) l) x)))) := by
                congr 1; rw [← K.add_assoc, K.add_comm (K.mul (K.ofNat n) u), K.add_assoc]
          _ = _ := (K.add_assoc ..).symm
    cases a with
    | nil => simp [Poly.deriv, Poly.derivAux, Poly.eval, K.mul_zero, K.add_zero]
    | cons u a =>
      change K.add (K.mul (K.ofNat 1) u) (K.mul x (Poly.eval K (Poly.derivAux K 2 a) x)) =
             K.add (K.add u (K.mul x (Poly.eval K a x))) (K.mul x (Poly.eval K (Poly.derivAux K 1 a) x))
      rw [show K.ofNat 1 = K.one from K.zero_add K.one, K.one_mul, haux 1 a, K.mul_add, K.add_assoc]
  induction p with
  | nil => simp [Poly.mul, Poly.deriv, Poly.eval, K.zero_mul, K.add_zero]
  | cons u p ih =>
    rw [show Poly.mul K (u :: p) q = Poly.add K (Poly.scale K u q) (K.zero :: Poly.mul K p q) from rfl,
        eval_deriv_add, eval_deriv_scale, hshift, ih, Poly.eval_mul]
    have hdu : Poly.eval K (Poly.deriv K (u :: p)) x =
        K.add (Poly.eval K p x) (K.mul x (Poly.eval K (Poly.deriv K p) x)) := by
      have : Poly.deriv K (u :: p) = Poly.deriv K (K.zero :: p) := rfl
      rw [this, hshift]
    rw [hdu]
    simp only [Poly.eval, K.mul_add, K.add_mul, K.mul_assoc]
    let A := K.mul u (Poly.eval K (Poly.deriv K q) x)
    let B := K.mul (Poly.eval K p x) (Poly.eval K q x)
    let C := K.mul x (K.mul (Poly.eval K (Poly.deriv K p) x) (Poly.eval K q x))
    let D := K.mul x (K.mul (Poly.eval K p x) (Poly.eval K (Poly.deriv K q) x))
    change K.add A (K.add B (K.add C D)) = K.add (K.add B C) (K.add A D)
    calc K.add A (K.add B (K.add C D))
        = K.add (K.add B (K.add C D)) A := K.add_comm ..
      _ = K.add B (K.add C (K.add D A)) := by rw [K.add_assoc, K.add_assoc]
      _ = K.add (K.add B C) (K.add A D) := by rw [← K.add_assoc, K.add_comm D A]

/-- **Fixed subfield `GF(p^r)`** of a splitting field of `X^{p^r} - X` in characteristic `p`. -/
structure SubF (E : Type) (KE : FinField E) (q : Nat) where
  val : E
  hfix : KE.pow val q = val

theorem SubF.ext {E : Type} {KE : FinField E} {q : Nat} {a b : SubF E KE q}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

/-- **Main Theorem (Erdos #552, ALL prime powers `q = p^r`):**
    For ALL primes `p >= 2` and ALL `r >= 1`, putting `q = p ^ r`, there exists
    a finite field `GF(q)` of exact cardinality `q` whose orthogonal polarity
    graph `ER_q` over `PG(2, F_q)`:
      1. has exactly `q^2 + q + 1` canonical vertices,
      2. is `C_4`-free, and
      3. every vertex has degree `>= q` (so at most `q^2` non-neighbors,
         hence no complement star `S_{q^2 + 1}`, proving `R(C_4, S_{q^2 + 1}) >= q^2 + q + 2`). -/
theorem erdos552_prime_pow_lower_bound {p r : Nat} (hp : IsPrime p) (hr : 1 <= r) :
    ∃ (F : Type) (K : FinField F),
      K.elems.length = p ^ r ∧
      (allPts K).length = (p ^ r) * (p ^ r) + (p ^ r) + 1 ∧
      SimpleGraph_C4Free (erAdj K) ∧
      (∀ v : Pt F K, ∃ nbrs : List (Pt F K),
        nbrs.Nodup ∧ p ^ r <= nbrs.length ∧ ∀ w, w ∈ nbrs -> erAdj K v w) := by
  let q := p ^ r
  have hq2 : 2 <= q := by
    have : p <= p ^ r := by
      cases r with
      | zero => omega
      | succ r' =>
        rw [Nat.pow_succ]
        exact Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero (by intro h; have := Nat.pow_pos (by have := hp.1; omega : 0 < p) (n := r'); omega))
    have := hp.1; omega
  let K0 := fpField hp
  let g0 : List (Fin p) := Poly.sub K0 (Poly.pow K0 (Poly.X K0) q) (Poly.X K0)
  have hlen_g0 : (Poly.trim K0 g0).length = q + 1 := by
    have hpow_len : ∀ n, (Poly.trim K0 (Poly.pow K0 (Poly.X K0) n)).length = n + 1 := by
      intro n
      induction n with
      | zero => simp [Poly.pow, Poly.trim, K0.one_ne_zero]
      | succ n ih =>
        have hX_len : (Poly.trim K0 (Poly.X K0)).length = 2 := by simp [Poly.X, Poly.trim, K0.one_ne_zero]
        have hX_ne : Poly.trim K0 (Poly.X K0) ≠ [] := fun h => by rw [h] at hX_len; simp at hX_len
        have hn_ne : Poly.trim K0 (Poly.pow K0 (Poly.X K0) n) ≠ [] := fun h => by rw [h] at ih; simp at ih
        have hm := Poly.trim_len_mul K0 (Poly.pow K0 (Poly.X K0) n) (Poly.X K0) hn_ne hX_ne
        rw [ih, hX_len] at hm
        show (Poly.trim K0 (Poly.mul K0 (Poly.pow K0 (Poly.X K0) n) (Poly.X K0))).length = n + 2
        omega
    have hsub_le := Poly.trim_len_sub_le K0 (Poly.pow K0 (Poly.X K0) q) (Poly.X K0)
    have hX_len : (Poly.trim K0 (Poly.X K0)).length = 2 := by simp [Poly.X, Poly.trim, K0.one_ne_zero]
    rw [hpow_len q, hX_len] at hsub_le
    have htop_nz : Poly.coeff K0 g0 q ≠ K0.zero := by
      rw [Poly.coeff_sub]
      have hXq : Poly.coeff K0 (Poly.X K0) q = K0.zero :=
        Poly.coeff_eq_zero_of_ge_trim K0 (by rw [hX_len]; omega)
      rw [hXq, K0.sub_eq_add_neg, K0.neg_zero, K0.add_zero]
      have hp_ne : Poly.trim K0 (Poly.pow K0 (Poly.X K0) q) ≠ [] := fun h => by have := hpow_len q; rw [h] at this; simp at this
      have hld := Poly.trim_cons_lead_ne_zero K0 hp_ne
      rw [Poly.lead_eq_coeff_last K0 hp_ne, hpow_len q] at hld
      exact hld
    have hge : q + 1 <= (Poly.trim K0 g0).length := by
      apply Classical.byContradiction; intro hlt
      exact htop_nz (Poly.coeff_eq_zero_of_ge_trim K0 (by omega))
    have hle : (Poly.trim K0 g0).length <= q + 1 := by
      have hmx : max (q + 1) 2 = q + 1 := by omega
      change (Poly.trim K0 g0).length <= max (q + 1) 2 at hsub_le
      rwa [hmx] at hsub_le
    exact Nat.le_antisymm hle hge
  have hg0_ne : Poly.trim K0 g0 ≠ [] := fun h => by rw [h] at hlen_g0; simp at hlen_g0
  -- Split g0(X) = X^q - X over a finite extension field E of characteristic p
  rcases exists_splitting_field K0 g0 hg0_ne with ⟨E, KE, phi, u, cs, hu_nz, hcs_eq⟩
  have hcharE : KE.ofNat p = KE.zero := phi.map_char (fpField_char hp)
  have hq_zero : KE.ofNat q = KE.zero := by
    cases r with
    | zero => omega
    | succ r' =>
      change KE.ofNat (p ^ (r' + 1)) = KE.zero
      rw [Nat.pow_succ, KE.ofNat_mul, hcharE, KE.mul_zero]
  let gE : List E := Poly.sub KE (Poly.pow KE (Poly.X KE) q) (Poly.X KE)
  have hgE_eq : Poly.pEq KE gE (phi.mapPoly g0) := fun i => by
    unfold gE g0
    rw [phi.mapPoly_sub, Poly.coeff_sub, Poly.coeff_sub]
    congr 1
    · rw [phi.mapPoly_pow (Poly.X K0) q i, phi.mapPoly_X]
    · rw [phi.mapPoly_X]
  have hgE_split : Poly.pEq KE gE (Poly.scale KE u (prodLinear KE cs)) :=
    Poly.pEq_trans KE hgE_eq hcs_eq
  -- Length of cs is exactly q = p^r
  have hcs_len : cs.length = q := by
    have h1 : (Poly.trim KE gE).length = q + 1 := by
      rw [(Poly.pEq_iff_trim_eq KE).mp hgE_eq, phi.mapPoly_len_trim, hlen_g0]
    have h2 : (Poly.trim KE (Poly.scale KE u (prodLinear KE cs))).length = cs.length + 1 := by
      have hsc_eq : Poly.pEq KE (Poly.scale KE u (prodLinear KE cs)) (Poly.mul KE [u] (prodLinear KE cs)) := fun i => by
        change Poly.coeff KE (Poly.scale KE u (prodLinear KE cs)) i =
               Poly.coeff KE (Poly.add KE (Poly.scale KE u (prodLinear KE cs)) [KE.zero]) i
        rw [Poly.coeff_add]
        cases i with
        | zero => simp [Poly.coeff, KE.add_zero]
        | succ _ => simp [Poly.coeff, KE.add_zero]
      have hu_len : (Poly.trim KE [u]).length = 1 := by simp [Poly.trim, hu_nz]
      have hu_ne : Poly.trim KE [u] ≠ [] := fun h => by rw [h] at hu_len; simp at hu_len
      have hpl_len := prodLinear_len KE cs
      have hpl_ne : Poly.trim KE (prodLinear KE cs) ≠ [] := fun h => by rw [h] at hpl_len; simp at hpl_len
      have hm := Poly.trim_len_mul KE [u] (prodLinear KE cs) hu_ne hpl_ne
      rw [← (Poly.pEq_iff_trim_eq KE).mp hsc_eq, hu_len, hpl_len] at hm
      omega
    rw [(Poly.pEq_iff_trim_eq KE).mp hgE_split, h2] at h1
    omega
  -- Every root of gE satisfies x^q = x
  have eval_prodLinear_mem : ∀ (l : List E) (x : E), x ∈ l -> Poly.eval KE (prodLinear KE l) x = KE.zero := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons c l ih =>
      simp only [prodLinear, Poly.eval_mul]
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [Poly.eval, KE.mul_zero, KE.add_zero, KE.mul_one, KE.neg_add_cancel, KE.zero_mul]
      · rw [ih hx', KE.mul_zero]
  have eval_gE_eq : ∀ x : E, Poly.eval KE gE x = KE.sub (KE.pow x q) x := fun x => by
    unfold gE; rw [Poly.eval_sub, Poly.eval_pow, Poly.eval_X]
  have hmem_fix : ∀ x : E, x ∈ cs -> KE.pow x q = x := fun x hx => by
    have h0 : Poly.eval KE gE x = KE.zero := by
      rw [← Poly.eval_trim KE gE x, (Poly.pEq_iff_trim_eq KE).mp hgE_split, Poly.eval_trim,
          Poly.eval_scale, eval_prodLinear_mem cs x hx, KE.mul_zero]
    rw [eval_gE_eq] at h0
    exact KE.eq_of_sub_eq_zero h0
  -- Separability: deriv(X^q - X) = -1, so cs.Nodup!
  have hderiv_gE : ∀ x : E, Poly.eval KE (Poly.deriv KE gE) x = KE.neg KE.one := by
    have hderiv_pow : ∀ n x, Poly.eval KE (Poly.deriv KE (Poly.pow KE (Poly.X KE) n)) x =
        KE.mul (KE.ofNat n) (KE.pow x (n - 1)) := by
      intro n
      induction n with
      | zero => intro x; simp [Poly.pow, Poly.deriv, Poly.derivAux, Poly.eval, FinField.ofNat, KE.zero_mul]
      | succ n ih =>
        intro x
        rw [show Poly.pow KE (Poly.X KE) (n + 1) = Poly.mul KE (Poly.pow KE (Poly.X KE) n) (Poly.X KE) from rfl,
            eval_deriv_mul, ih x, Poly.eval_X, Poly.eval_pow, Poly.eval_X,
            show Poly.eval KE (Poly.deriv KE (Poly.X KE)) x = KE.one by
              simp [Poly.X, Poly.deriv, Poly.derivAux, Poly.eval, FinField.ofNat, KE.zero_add, KE.one_mul, KE.mul_zero, KE.add_zero],
            KE.mul_one]
        cases n with
        | zero => simp [FinField.ofNat, FinField.pow, KE.zero_mul, KE.zero_add, KE.one_mul]
        | succ n =>
          simp only [Nat.add_sub_cancel, FinField.pow, KE.mul_assoc]
          change KE.add (KE.mul (KE.ofNat (n + 1)) (KE.mul (KE.pow x n) x)) (KE.mul (KE.pow x n) x) =
                 KE.mul (KE.add (KE.ofNat (n + 1)) KE.one) (KE.mul (KE.pow x n) x)
          rw [KE.add_mul, KE.one_mul]
    intro x
    unfold gE Poly.sub
    rw [eval_deriv_add, hderiv_pow q x, hq_zero, KE.zero_mul, KE.zero_add]
    have hneg_d : Poly.eval KE (Poly.deriv KE (Poly.neg KE (Poly.X KE))) x = KE.neg KE.one := by
      simp [Poly.neg, Poly.X, Poly.deriv, Poly.derivAux, Poly.eval, FinField.ofNat, KE.zero_add, KE.one_mul, KE.mul_zero, KE.add_zero]
    exact hneg_d
  have hcs_nodup : cs.Nodup := by
    have hsplit_twice : ∀ (l : List E) (x : E), x ∈ l ->
        ∃ l', Poly.pEq KE (prodLinear KE l) (Poly.mul KE [KE.neg x, KE.one] (prodLinear KE l')) := by
      intro l x hx
      induction l with
      | nil => cases hx
      | cons c l ih =>
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨l, Poly.pEq_refl KE _⟩
        · rcases ih hx' with ⟨l', hl'⟩
          refine ⟨c :: l', ?_⟩
          exact Poly.pEq_trans KE (Poly.mul_congr KE (Poly.pEq_refl KE _) hl') <|
            Poly.pEq_trans KE (Poly.pEq_symm KE (Poly.mul_assoc KE [KE.neg c, KE.one] [KE.neg x, KE.one] _)) <|
            Poly.pEq_trans KE (Poly.mul_congr_left KE _ (Poly.mul_comm KE [KE.neg c, KE.one] [KE.neg x, KE.one])) <|
            Poly.mul_assoc KE [KE.neg x, KE.one] [KE.neg c, KE.one] _
    have hnd_from_sep : ∀ (l : List E),
        (∀ x, x ∈ l -> ∀ l', Poly.pEq KE (prodLinear KE l) (Poly.mul KE [KE.neg x, KE.one] (prodLinear KE l')) -> x ∉ l') ->
        l.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons c l ih =>
        intro hsep
        refine List.nodup_cons.mpr ⟨hsep c (List.mem_cons_self ..) l (Poly.pEq_refl KE _), ih ?_⟩
        intro x hx l' hl' hxin
        rcases hsplit_twice l' x hxin with ⟨l'', hl''⟩
        apply hsep x (List.mem_cons_of_mem c hx) (c :: l')
        · exact Poly.pEq_trans KE (Poly.mul_congr KE (Poly.pEq_refl KE _) hl') <|
            Poly.pEq_trans KE (Poly.pEq_symm KE (Poly.mul_assoc KE [KE.neg c, KE.one] [KE.neg x, KE.one] _)) <|
            Poly.pEq_trans KE (Poly.mul_congr_left KE _ (Poly.mul_comm KE [KE.neg c, KE.one] [KE.neg x, KE.one])) <|
            Poly.mul_assoc KE [KE.neg x, KE.one] [KE.neg c, KE.one] _
        · exact List.mem_cons_of_mem c (by exact hxin)
    apply hnd_from_sep cs
    intro x _ l' hl' hxin
    rcases hsplit_twice l' x hxin with ⟨l'', hl''⟩
    have hg_sq : Poly.pEq KE gE (Poly.scale KE u (Poly.mul KE [KE.neg x, KE.one] (Poly.mul KE [KE.neg x, KE.one] (prodLinear KE l'')))) :=
      Poly.pEq_trans KE hgE_split fun i => by
        rw [Poly.coeff_scale, Poly.coeff_scale, hl' i,
            Poly.mul_congr KE (Poly.pEq_refl KE _) hl'' i]
    have hd := eval_deriv_pEq KE hg_sq x
    rw [hderiv_gE x, eval_deriv_scale, eval_deriv_mul, eval_deriv_mul] at hd
    have hz : Poly.eval KE [KE.neg x, KE.one] x = KE.zero := by
      simp [Poly.eval, KE.mul_zero, KE.add_zero, KE.mul_one, KE.neg_add_cancel]
    simp only [Poly.eval_mul, hz, KE.mul_zero, KE.zero_mul, KE.add_zero] at hd
    have h10 : KE.one = KE.zero := by
      have := congrArg KE.neg hd
      rw [KE.neg_neg, KE.neg_zero] at this; exact this
    exact KE.one_ne_zero h10
  -- Every element x with x^q = x is in cs (since eval gE x = 0 and cs splits gE)
  have eval_prodLinear_zero_mem : ∀ (l : List E) (x : E),
      Poly.eval KE (prodLinear KE l) x = KE.zero -> x ∈ l := by
    intro l x
    induction l with
    | nil =>
      intro h; simp [prodLinear, Poly.eval, KE.mul_zero, KE.add_zero] at h
      exact absurd h KE.one_ne_zero
    | cons c l ih =>
      intro h
      rw [show prodLinear KE (c :: l) = Poly.mul KE [KE.neg c, KE.one] (prodLinear KE l) from rfl,
          Poly.eval_mul] at h
      rcases KE.mul_eq_zero h with h1 | h2
      · have hxc : x = c := by
          have : KE.add (KE.neg c) x = KE.zero := by
            simpa [Poly.eval, KE.mul_zero, KE.add_zero, KE.mul_one] using h1
          exact KE.add_left_cancel (a := KE.neg c) (by rw [this, KE.neg_add_cancel])
        rw [hxc]; exact List.Mem.head l
      · right; exact ih h2
  have hfix_mem : ∀ x : E, KE.pow x q = x -> x ∈ cs := fun x hx => by
    have h0 : Poly.eval KE gE x = KE.zero := by rw [eval_gE_eq, hx, KE.sub_eq_zero_of_eq rfl]
    rw [← Poly.eval_trim KE gE x, (Poly.pEq_iff_trim_eq KE).mp hgE_split, Poly.eval_trim, Poly.eval_scale] at h0
    exact eval_prodLinear_zero_mem cs x ((KE.mul_eq_zero h0).resolve_left hu_nz)
  -- Assemble the subfield GF(q) = SubF E KE q!
  let subElems : List (SubF E KE q) := cs.pmap (fun x hx => ⟨x, hmem_fix x hx⟩) (fun _ h => h)
  have hsub_len : subElems.length = q := by
    simp [subElems, List.length_pmap, hcs_len]
  have hsub_nodup : subElems.Nodup := by
    have hmap : subElems.map SubF.val = cs := by
      simp [subElems, List.map_pmap]
    have hnd_map : ∀ {α β : Type} (l : List α) (g : α -> β), (l.map g).Nodup -> l.Nodup := by
      intro α β l g
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a l ih =>
        intro hnd
        have ⟨ha, hl⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun hmem => ha (List.mem_map.mpr ⟨a, hmem, rfl⟩), ih hl⟩
    exact hnd_map subElems SubF.val (hmap ▸ hcs_nodup)
  have hsub_mem : ∀ x : SubF E KE q, x ∈ subElems := fun x => by
    have hx : x.val ∈ cs := hfix_mem x.val x.hfix
    simp [subElems, List.mem_pmap]
    exact ⟨x.val, hx, SubF.ext rfl⟩
  let Kq : FinField (SubF E KE q) :=
    { zero := ⟨KE.zero, KE.zero_pow (by omega)⟩
      one := ⟨KE.one, KE.one_pow q⟩
      add := fun a b => ⟨KE.add a.val b.val, by rw [frob_pow_add KE hp hcharE r, a.hfix, b.hfix]⟩
      sub := fun a b => ⟨KE.sub a.val b.val, by
        rw [KE.sub_eq_add_neg, frob_pow_add KE hp hcharE r, a.hfix]
        congr 1
        rw [KE.neg_pow_even_odd]
        by_cases hev : q % 2 = 0
        · have hp2 : p = 2 := by
            have hd2 : 2 ∣ p ^ r := Nat.dvd_of_mod_eq_zero hev
            have h2p : IsPrime 2 := ⟨by omega, fun d hd => by
              have hle := Nat.le_of_dvd (by omega) hd
              cases d with | zero => simp at hd | succ d => cases d with | zero => left; rfl | succ d => right; omega⟩
            have haux : ∀ m, 2 ∣ p ^ m -> 2 ∣ p := by
              intro m; induction m with
              | zero => intro ⟨k, hk⟩; change 1 = 2 * k at hk; omega
              | succ m ihm =>
                intro h; rw [Nat.pow_succ] at h
                rcases prime_dvd_mul_nat h2p h with h1 | h2
                · exact ihm h1
                · exact h2
            rcases hp.2 2 (haux r hd2) with h1 | h2
            · omega
            · exact h2.symm
          have h2z : KE.add KE.one KE.one = KE.zero := by
            have h2e : KE.ofNat 2 = KE.zero := hp2 ▸ hcharE
            change KE.add (KE.add KE.zero KE.one) KE.one = KE.zero at h2e
            rwa [KE.zero_add] at h2e
          have hnb : KE.neg b.val = b.val := by
            apply KE.add_left_cancel (a := b.val)
            rw [KE.add_neg, ← KE.one_mul b.val, ← KE.add_mul, h2z, KE.zero_mul]
          rw [ite_eq_left hev, b.hfix, hnb]
        · rw [ite_eq_right hev, b.hfix]⟩
      neg := fun a => ⟨KE.neg a.val, by
        rw [KE.neg_pow_even_odd]
        by_cases hev : q % 2 = 0
        · have hp2 : p = 2 := by
            have hd2 : 2 ∣ p ^ r := Nat.dvd_of_mod_eq_zero hev
            have h2p : IsPrime 2 := ⟨by omega, fun d hd => by
              have hle := Nat.le_of_dvd (by omega) hd
              cases d with | zero => simp at hd | succ d => cases d with | zero => left; rfl | succ d => right; omega⟩
            have haux : ∀ m, 2 ∣ p ^ m -> 2 ∣ p := by
              intro m; induction m with
              | zero => intro ⟨k, hk⟩; change 1 = 2 * k at hk; omega
              | succ m ihm =>
                intro h; rw [Nat.pow_succ] at h
                rcases prime_dvd_mul_nat h2p h with h1 | h2
                · exact ihm h1
                · exact h2
            rcases hp.2 2 (haux r hd2) with h1 | h2
            · omega
            · exact h2.symm
          have h2z : KE.add KE.one KE.one = KE.zero := by
            have h2e : KE.ofNat 2 = KE.zero := hp2 ▸ hcharE
            change KE.add (KE.add KE.zero KE.one) KE.one = KE.zero at h2e
            rwa [KE.zero_add] at h2e
          have hna : KE.neg a.val = a.val := by
            apply KE.add_left_cancel (a := a.val)
            rw [KE.add_neg, ← KE.one_mul a.val, ← KE.add_mul, h2z, KE.zero_mul]
          rw [ite_eq_left hev, a.hfix, hna]
        · rw [ite_eq_right hev, a.hfix]⟩
      mul := fun a b => ⟨KE.mul a.val b.val, by rw [KE.mul_pow, a.hfix, b.hfix]⟩
      inv := fun a =>
        let _ : Decidable (a.val = KE.zero) := Classical.propDecidable _
        if ha : a.val = KE.zero then ⟨KE.zero, KE.zero_pow (by omega)⟩
        else ⟨KE.inv a.val, by
          apply KE.mul_left_cancel (a := a.val) ha
          calc KE.mul a.val (KE.pow (KE.inv a.val) q)
              = KE.mul (KE.pow a.val q) (KE.pow (KE.inv a.val) q) := by rw [a.hfix]
            _ = KE.pow (KE.mul a.val (KE.inv a.val)) q := (KE.mul_pow ..).symm
            _ = KE.pow KE.one q := by rw [KE.mul_inv a.val ha]
            _ = KE.one := KE.one_pow q
            _ = KE.mul a.val (KE.inv a.val) := (KE.mul_inv a.val ha).symm⟩
      elems := subElems
      elems_nodup := hsub_nodup
      mem_elems := hsub_mem
      one_ne_zero := fun h => KE.one_ne_zero (congrArg SubF.val h)
      add_comm := fun a b => SubF.ext (KE.add_comm a.val b.val)
      add_assoc := fun a b c => SubF.ext (KE.add_assoc a.val b.val c.val)
      zero_add := fun a => SubF.ext (KE.zero_add a.val)
      add_zero := fun a => SubF.ext (KE.add_zero a.val)
      add_neg := fun a => SubF.ext (KE.add_neg a.val)
      sub_eq_add_neg := fun a b => SubF.ext (KE.sub_eq_add_neg a.val b.val)
      mul_comm := fun a b => SubF.ext (KE.mul_comm a.val b.val)
      mul_assoc := fun a b c => SubF.ext (KE.mul_assoc a.val b.val c.val)
      one_mul := fun a => SubF.ext (KE.one_mul a.val)
      mul_one := fun a => SubF.ext (KE.mul_one a.val)
      zero_mul := fun a => SubF.ext (KE.zero_mul a.val)
      mul_zero := fun a => SubF.ext (KE.mul_zero a.val)
      mul_add := fun a b c => SubF.ext (KE.mul_add a.val b.val c.val)
      add_mul := fun a b c => SubF.ext (KE.add_mul a.val b.val c.val)
      mul_inv := fun a ha => SubF.ext <| by
        have hv : a.val ≠ KE.zero := fun h => ha (SubF.ext h)
        simp only [hv, dite_false]
        exact KE.mul_inv a.val hv }
  have hpb := polarity_lower_bound Kq
  refine ⟨SubF E KE q, Kq, hsub_len, ?_, hpb.2.1, ?_⟩
  · rw [hpb.1, hsub_len]
  · intro v
    rcases hpb.2.2 v with ⟨nbrs, hnd, hdeg, hadj⟩
    exact ⟨nbrs, hnd, Nat.le_trans (Nat.le_of_eq hsub_len.symm) hdeg, hadj⟩

end GaloisField

end Erdos552PrimePow

/-! ### Axiom audit -/

#print axioms Erdos552PrimePow.erGraph_isC4Free
#print axioms Erdos552PrimePow.erGraph_deg_ge
#print axioms Erdos552PrimePow.polarity_lower_bound
#print axioms Erdos552PrimePow.exists_splitting_field
#print axioms Erdos552PrimePow.erdos552_prime_pow_lower_bound
