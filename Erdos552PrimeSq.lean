/-
Erdos #552 (Erdos-Renyi orthogonal polarity graph ER_{p^2} over PG(2, F_{p^2})):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Extends Erdos552Polarity.lean from prime orders q = p to all prime-square orders
q = p^2 (p >= 2 prime, covering q = 4, 9, 25, 49, 121, ...):
  1. Abstract finite field `FinField` + canonical projective plane `PG(2, F)`.
  2. Generic orthogonal polarity graph `ER(F)` on q^2 + q + 1 vertices:
       - `erGraph_isC4Free`: C_4-free via 3D cross product over F.
       - `erGraph_deg_ge`: deg(v) >= q for every vertex v via pigeonhole on F.
       - `polarity_lower_bound`: q^2 + q + 1 vertices, C_4-free, deg >= q.
  3. Explicit construction of `F_{p^2}` for every prime p >= 2 using an
     irreducible quadratic x^2 - c*x - d over F_p (exists for all primes p >= 2:
     x^2 + x + 1 for p = 2, and x^2 - d for a non-residue d when p >= 3).
  4. Main theorem `erdos552_prime_sq_lower_bound`: for ALL primes p >= 2,
     with q = p * p, ER_{p^2} has q^2 + q + 1 vertices, is C_4-free, and
     has minimum degree >= q (hence no complement star S_{q^2 + 1}, proving
     R(C_4, S_{p^4 + 1}) >= p^4 + p^2 + 2).
-/

namespace Erdos552PrimeSq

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

theorem eq_of_sub_eq_sub_zero {a b c d : F}
    (h1 : K.add (K.sub a b) (K.add c d) = K.add (K.add c d) K.zero) : a = b := by
  rw [K.add_zero, K.add_comm (K.sub a b)] at h1
  exact K.eq_of_sub_eq_zero (K.add_left_cancel (by rw [h1, K.add_zero]))

theorem mul_neg (a b : F) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a (K.neg b)) (K.mul a b) = K.add (K.neg (K.mul a b)) (K.mul a b) := by
    rw [← K.mul_add, K.neg_add_cancel, K.mul_zero, K.neg_add_cancel]
  exact K.add_right_cancel h

theorem neg_mul (a b : F) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, K.mul_neg, K.mul_comm]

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

theorem mul_right_cancel {a b c : F} (hc : c ≠ K.zero) (h : K.mul a c = K.mul b c) : a = b := by
  rw [K.mul_comm a c, K.mul_comm b c] at h
  exact K.mul_left_cancel hc h

/-- Clean algebraic helper: if `t1 + t3 + t5 = t4 + t2 + t5`... actually we just need:
    `a = b` follows from `a + t2 + t4 = b + t2 + t4` after rearranging. -/
theorem eq_of_add_cancel_two {a b c : F}
    (h : K.add a c = K.add b c) : a = b :=
  K.add_right_cancel h

theorem swap_mid (a b c d : F) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc a b, K.add_comm b (K.add c d), K.add_assoc c d b,
      ← K.add_assoc a c, K.add_comm d b]

theorem sub_eq_of_add_eq {a b c : F} (h : K.add c b = a) : K.sub a b = c := by
  have h1 := congrArg (fun t => K.sub t b) h
  rw [K.sub_add_cancel] at h1
  exact h1.symm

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

theorem ortho_symm {F : Type} (K : FinField F) (u v : Pt F K) : ortho K u v -> ortho K v u := by
  intro h
  unfold ortho dot at h ⊢
  rw [K.mul_comm v.x u.x, K.mul_comm v.y u.y, K.mul_comm v.z u.z]
  exact h

theorem erAdj_symm {F : Type} (K : FinField F) (u v : Pt F K) : erAdj K u v -> erAdj K v u :=
  fun ⟨hne, ho⟩ => ⟨hne.symm, ortho_symm K u v ho⟩

theorem erAdj_irrefl {F : Type} (K : FinField F) (u : Pt F K) : ¬ erAdj K u u :=
  fun ⟨hne, _⟩ => hne rfl

def SimpleGraph_C4Free {V : Type} (adj : V -> V -> Prop) : Prop :=
  ∀ u1 u2 v1 v2 : V,
    u1 ≠ u2 -> v1 ≠ v2 ->
    adj u1 v1 -> adj u1 v2 -> adj u2 v1 -> adj u2 v2 -> False

/-- If `u = t * v` with `t != 0` for canonical points `u, v`, then `u = v`. -/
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

/-- If `a` and `b` are both orthogonal to `w`, then `a x b` is proportional to `w`:
    `(a x b)_x * w_y = (a x b)_y * w_x`,
    `(a x b)_x * w_z = (a x b)_z * w_x`,
    `(a x b)_y * w_z = (a x b)_z * w_y`. -/
theorem cross_parallel {F : Type} (K : FinField F) (a b w : Pt F K)
    (ha : ortho K a w) (hb : ortho K b w) :
    K.mul (crossX K a.y a.z b.y b.z) w.y = K.mul (crossY K a.x a.z b.x b.z) w.x ∧
    K.mul (crossX K a.y a.z b.y b.z) w.z = K.mul (crossZ K a.x a.y b.x b.y) w.x ∧
    K.mul (crossY K a.x a.z b.x b.z) w.z = K.mul (crossZ K a.x a.y b.x b.y) w.y := by
  unfold ortho dot at ha hb
  have hxy : K.mul (crossX K a.y a.z b.y b.z) w.y = K.mul (crossY K a.x a.z b.x b.z) w.x := by
    unfold crossX crossY
    rw [K.sub_mul, K.sub_mul]
    rw [K.mul_assoc a.y b.z w.y]
    apply K.eq_of_sub_eq_sub_add
      (t1 := K.mul a.y (K.mul b.z w.y))
      (t2 := K.mul (K.mul a.z b.y) w.y)
      (t3 := K.mul (K.mul a.z b.x) w.x)
      (t4 := K.mul (K.mul a.x b.z) w.x)
      (t5 := K.mul b.z (K.mul a.z w.z))
    · have h := congrArg (fun t => K.mul b.z t) ha
      rw [K.mul_zero] at h
      simp only [K.mul_add] at h
      have h1 : K.mul b.z (K.mul a.x w.x) = K.mul (K.mul a.x b.z) w.x := by
        rw [← K.mul_assoc, K.mul_comm b.z a.x]
      have h2 : K.mul b.z (K.mul a.y w.y) = K.mul a.y (K.mul b.z w.y) := by
        rw [← K.mul_assoc, K.mul_comm b.z a.y, K.mul_assoc]
      rw [h1, h2] at h; exact h
    · have h := congrArg (fun t => K.mul a.z t) hb
      rw [K.mul_zero] at h
      simp only [K.mul_add] at h
      have h1 : K.mul a.z (K.mul b.x w.x) = K.mul (K.mul a.z b.x) w.x := by
        rw [← K.mul_assoc]
      have h2 : K.mul a.z (K.mul b.y w.y) = K.mul (K.mul a.z b.y) w.y := by
        rw [← K.mul_assoc]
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
      rw [K.mul_zero] at h
      simp only [K.mul_add] at h
      have h1 : K.mul a.y (K.mul b.x w.x) = K.mul (K.mul a.y b.x) w.x := by
        rw [← K.mul_assoc]
      have h2 : K.mul a.y (K.mul b.z w.z) = K.mul (K.mul a.y b.z) w.z := by
        rw [← K.mul_assoc]
      rw [h1, h2, K.add_assoc, K.add_comm (K.mul a.y (K.mul b.y w.y)), ← K.add_assoc] at h
      exact h
    · have h := congrArg (fun t => K.mul b.y t) ha
      rw [K.mul_zero] at h
      simp only [K.mul_add] at h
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
      rw [K.mul_zero] at h
      simp only [K.mul_add] at h
      have h1 : K.mul b.x (K.mul a.y w.y) = K.mul (K.mul a.y b.x) w.y := by
        rw [← K.mul_assoc, K.mul_comm b.x a.y]
      have h2 : K.mul b.x (K.mul a.z w.z) = K.mul (K.mul a.z b.x) w.z := by
        rw [← K.mul_assoc, K.mul_comm b.x a.z]
      rw [K.add_comm (K.mul b.x (K.mul a.x w.x)), K.add_assoc,
          K.add_comm (K.mul b.x (K.mul a.x w.x)), ← K.add_assoc, h1, h2] at h
      exact h
    · have h := congrArg (fun t => K.mul a.x t) hb
      rw [K.mul_zero] at h
      simp only [K.mul_add] at h
      have h1 : K.mul a.x (K.mul b.x w.x) = K.mul b.x (K.mul a.x w.x) := by
        rw [← K.mul_assoc, K.mul_comm a.x b.x, K.mul_assoc]
      have h2 : K.mul a.x (K.mul b.y w.y) = K.mul (K.mul a.x b.y) w.y := by
        rw [← K.mul_assoc]
      have h3 : K.mul a.x (K.mul b.z w.z) = K.mul (K.mul a.x b.z) w.z := by
        rw [← K.mul_assoc]
      rw [K.add_comm (K.mul a.x (K.mul b.x w.x)), K.add_assoc,
          K.add_comm (K.mul a.x (K.mul b.x w.x)), ← K.add_assoc, h1, h2, h3] at h
      exact h
  exact ⟨hxy, hxz, hyz⟩

/-- Two canonical points both parallel to a nonzero vector `c` must be equal. -/
theorem eq_of_both_parallel {F : Type} (K : FinField F) (u v : Pt F K)
    {cx cy cz : F} (hcnz : cx ≠ K.zero ∨ cy ≠ K.zero ∨ cz ≠ K.zero)
    (hu : K.mul cx u.y = K.mul cy u.x ∧ K.mul cx u.z = K.mul cz u.x ∧ K.mul cy u.z = K.mul cz u.y)
    (hv : K.mul cx v.y = K.mul cy v.x ∧ K.mul cx v.z = K.mul cz v.x ∧ K.mul cy v.z = K.mul cz v.y) :
    u = v := by
  have h1 := hu.1; have h2 := hu.2.1; have h3 := hu.2.2
  have g1 := hv.1; have g2 := hv.2.1; have g3 := hv.2.2
  by_cases hcx : cx ≠ K.zero
  · have hux_nz : u.x ≠ K.zero := by
      intro hux
      rw [hux, K.mul_zero] at h1 h2
      have huy : u.y = K.zero := (K.mul_eq_zero h1).resolve_left hcx
      have huz : u.z = K.zero := (K.mul_eq_zero h2).resolve_left hcx
      rcases u.not_all_zero with hx | hy | hz
      · exact hx hux
      · exact hy huy
      · exact hz huz
    have hvx_nz : v.x ≠ K.zero := by
      intro hvx
      rw [hvx, K.mul_zero] at g1 g2
      have hvy : v.y = K.zero := (K.mul_eq_zero g1).resolve_left hcx
      have hvz : v.z = K.zero := (K.mul_eq_zero g2).resolve_left hcx
      rcases v.not_all_zero with hx | hy | hz
      · exact hx hvx
      · exact hy hvy
      · exact hz hvz
    let t := K.mul u.x (K.inv v.x)
    have ht : t ≠ K.zero := by
      intro h0
      rcases K.mul_eq_zero h0 with hx | hi
      · exact hux_nz hx
      · have := K.mul_inv v.x hvx_nz; rw [hi, K.mul_zero] at this; exact K.one_ne_zero this.symm
    have hx : u.x = K.mul t v.x := by
      show u.x = K.mul (K.mul u.x (K.inv v.x)) v.x
      rw [K.mul_assoc, K.inv_mul hvx_nz, K.mul_one]
    have hy : u.y = K.mul t v.y := by
      apply K.mul_left_cancel hcx
      calc K.mul cx u.y = K.mul cy u.x := h1
        _ = K.mul cy (K.mul t v.x) := by rw [← hx]
        _ = K.mul t (K.mul cy v.x) := by rw [← K.mul_assoc, K.mul_comm cy t, K.mul_assoc]
        _ = K.mul t (K.mul cx v.y) := by rw [g1]
        _ = K.mul cx (K.mul t v.y) := by rw [← K.mul_assoc, K.mul_comm t cx, K.mul_assoc]
    have hz : u.z = K.mul t v.z := by
      apply K.mul_left_cancel hcx
      calc K.mul cx u.z = K.mul cz u.x := h2
        _ = K.mul cz (K.mul t v.x) := by rw [← hx]
        _ = K.mul t (K.mul cz v.x) := by rw [← K.mul_assoc, K.mul_comm cz t, K.mul_assoc]
        _ = K.mul t (K.mul cx v.z) := by rw [g2]
        _ = K.mul cx (K.mul t v.z) := by rw [← K.mul_assoc, K.mul_comm t cx, K.mul_assoc]
    exact eq_of_scaled K u v ht hx hy hz
  · have hcx0 : cx = K.zero := by
      by_cases h : cx = K.zero
      · exact h
      · exact absurd h hcx
    rw [hcx0, K.zero_mul] at h1 h2 g1 g2
    by_cases hcy : cy ≠ K.zero
    · have hux0 : u.x = K.zero := (K.mul_eq_zero h1.symm).resolve_left hcy
      have hvx0 : v.x = K.zero := (K.mul_eq_zero g1.symm).resolve_left hcy
      have huy_nz : u.y ≠ K.zero := by
        intro huy
        rw [huy, K.mul_zero] at h3
        have huz : u.z = K.zero := (K.mul_eq_zero h3).resolve_left hcy
        rcases u.not_all_zero with hx | hy | hz
        · exact hx hux0
        · exact hy huy
        · exact hz huz
      have hvy_nz : v.y ≠ K.zero := by
        intro hvy
        rw [hvy, K.mul_zero] at g3
        have hvz : v.z = K.zero := (K.mul_eq_zero g3).resolve_left hcy
        rcases v.not_all_zero with hx | hy | hz
        · exact hx hvx0
        · exact hy hvy
        · exact hz hvz
      let t := K.mul u.y (K.inv v.y)
      have ht : t ≠ K.zero := by
        intro h0
        rcases K.mul_eq_zero h0 with hy | hi
        · exact huy_nz hy
        · have := K.mul_inv v.y hvy_nz; rw [hi, K.mul_zero] at this; exact K.one_ne_zero this.symm
      have hx : u.x = K.mul t v.x := by rw [hux0, hvx0, K.mul_zero]
      have hy : u.y = K.mul t v.y := by
        show u.y = K.mul (K.mul u.y (K.inv v.y)) v.y
        rw [K.mul_assoc, K.inv_mul hvy_nz, K.mul_one]
      have hz : u.z = K.mul t v.z := by
        apply K.mul_left_cancel hcy
        calc K.mul cy u.z = K.mul cz u.y := h3
          _ = K.mul cz (K.mul t v.y) := by rw [← hy]
          _ = K.mul t (K.mul cz v.y) := by rw [← K.mul_assoc, K.mul_comm cz t, K.mul_assoc]
          _ = K.mul t (K.mul cy v.z) := by rw [g3]
          _ = K.mul cy (K.mul t v.z) := by rw [← K.mul_assoc, K.mul_comm t cy, K.mul_assoc]
      exact eq_of_scaled K u v ht hx hy hz
    · have hcy0 : cy = K.zero := by
        by_cases h : cy = K.zero
        · exact h
        · exact absurd h hcy
      have hcz : cz ≠ K.zero := by
        rcases hcnz with hx | hy | hz
        · exact absurd hcx0 hx
        · exact absurd hcy0 hy
        · exact hz
      rw [hcy0, K.zero_mul] at h3 g3
      have hux0 : u.x = K.zero := (K.mul_eq_zero h2.symm).resolve_left hcz
      have huy0 : u.y = K.zero := (K.mul_eq_zero h3.symm).resolve_left hcz
      have hvx0 : v.x = K.zero := (K.mul_eq_zero g2.symm).resolve_left hcz
      have hvy0 : v.y = K.zero := (K.mul_eq_zero g3.symm).resolve_left hcz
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

/-- **Theorem 1 (`ER(F)` is `C_4`-free for every finite field `F`):** -/
theorem erGraph_isC4Free {F : Type} (K : FinField F) : SimpleGraph_C4Free (erAdj K) := by
  intro u1 u2 v1 v2 hu hv h11 h12 h21 h22
  have hv1u1 : ortho K u1 v1 := h11.2
  have hv2u1 : ortho K u1 v2 := h12.2
  have hv1u2 : ortho K u2 v1 := h21.2
  have hv2u2 : ortho K u2 v2 := h22.2
  have hcp1 := cross_parallel K u1 u2 v1 hv1u1 hv1u2
  have hcp2 := cross_parallel K u1 u2 v2 hv2u1 hv2u2
  by_cases hcnz : crossX K u1.y u1.z u2.y u2.z ≠ K.zero ∨
                  crossY K u1.x u1.z u2.x u2.z ≠ K.zero ∨
                  crossZ K u1.x u1.y u2.x u2.y ≠ K.zero
  · exact hv (eq_of_both_parallel K v1 v2 hcnz hcp1 hcp2)
  · -- All three cross-product components are zero, so u1 and u2 are proportional, hence u1 = u2!
    have hx0 : K.mul u1.y u2.z = K.mul u1.z u2.y := by
      have : crossX K u1.y u1.z u2.y u2.z = K.zero := by
        by_cases h : crossX K u1.y u1.z u2.y u2.z = K.zero
        · exact h
        · exact absurd (Or.inl h) hcnz
      exact K.eq_of_sub_eq_zero this
    have hy0 : K.mul u1.z u2.x = K.mul u1.x u2.z := by
      have : crossY K u1.x u1.z u2.x u2.z = K.zero := by
        by_cases h : crossY K u1.x u1.z u2.x u2.z = K.zero
        · exact h
        · exact absurd (Or.inr (Or.inl h)) hcnz
      exact K.eq_of_sub_eq_zero this
    have hz0 : K.mul u1.x u2.y = K.mul u1.y u2.x := by
      have : crossZ K u1.x u1.y u2.x u2.y = K.zero := by
        by_cases h : crossZ K u1.x u1.y u2.x u2.y = K.zero
        · exact h
        · exact absurd (Or.inr (Or.inr h)) hcnz
      exact K.eq_of_sub_eq_zero this
    have hpar_u1 : K.mul u1.x u1.y = K.mul u1.y u1.x ∧
                   K.mul u1.x u1.z = K.mul u1.z u1.x ∧
                   K.mul u1.y u1.z = K.mul u1.z u1.y :=
      ⟨K.mul_comm _ _, K.mul_comm _ _, K.mul_comm _ _⟩
    have hpar_u2 : K.mul u1.x u2.y = K.mul u1.y u2.x ∧
                   K.mul u1.x u2.z = K.mul u1.z u2.x ∧
                   K.mul u1.y u2.z = K.mul u1.z u2.y :=
      ⟨hz0, hy0.symm, hx0⟩
    exact hu (eq_of_both_parallel K u1 u2 u1.not_all_zero hpar_u1 hpar_u2)

/-! ### Section 3: Exact point count `q^2 + q + 1` and minimum degree `>= q` -/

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

theorem mem_allPts {F : Type} (K : FinField F) (u : Pt F K) : u ∈ allPts K := by
  unfold allPts
  rcases u.canon with hx | ⟨hx, hy⟩ | ⟨hx, hy, hz⟩
  · apply List.mem_cons_of_mem
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨u.y, K.mem_elems u.y, ?_⟩
    refine List.mem_map.mpr ⟨u.z, K.mem_elems u.z, ?_⟩
    exact Pt.ext hx.symm rfl rfl
  · apply List.mem_cons_of_mem
    apply List.mem_append_left
    refine List.mem_map.mpr ⟨u.z, K.mem_elems u.z, ?_⟩
    exact Pt.ext hx.symm hy.symm rfl
  · apply List.mem_cons.mpr
    left
    exact Pt.ext hx hy hz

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

/-- Every vertex `v` in `PG(2, F)` is orthogonal to at least `q + 1` distinct canonical points. -/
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
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨s, _, hs⟩
        have hx : K.one = K.zero := congrArg Pt.x hs
        exact K.one_ne_zero hx
      · exact map_nodup_of_inj (fun a b h => congrArg Pt.y h) K.elems_nodup
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · unfold ortho dot w0
        simp only [K.mul_zero, K.zero_add, K.mul_one]
        rw [← K.mul_assoc, K.mul_comm v.z (K.neg v.y), K.mul_assoc, K.mul_inv v.z hvz,
            K.mul_one, K.add_neg]
      · rcases List.mem_map.mp hmem with ⟨s, _, rfl⟩
        unfold ortho dot f1
        simp only [K.mul_one]
        rw [← K.mul_assoc, K.mul_comm v.z (K.neg (K.add v.x (K.mul v.y s))),
            K.mul_assoc, K.mul_inv v.z hvz, K.mul_one, K.add_neg]
  · have hvz0 : v.z = K.zero := by
      by_cases h : v.z = K.zero
      · exact h
      · exact absurd h hvz
    by_cases hvy : v.y ≠ K.zero
    · let f2 : F -> Pt F K := fun s =>
        { x := K.one, y := K.mul (K.neg v.x) (K.inv v.y), z := s,
          canon := Or.inl rfl }
      let w0 : Pt F K :=
        { x := K.zero, y := K.zero, z := K.one,
          canon := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩) }
      refine ⟨w0 :: K.elems.map f2, ?_, by simp, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨s, _, hs⟩
          have hx : K.one = K.zero := congrArg Pt.x hs
          exact K.one_ne_zero hx
        · exact map_nodup_of_inj (fun a b h => congrArg Pt.z h) K.elems_nodup
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · unfold ortho dot w0
          simp only [hvz0, K.mul_zero, K.zero_mul, K.zero_add]
        · rcases List.mem_map.mp hmem with ⟨s, _, rfl⟩
          unfold ortho dot f2
          simp only [hvz0, K.mul_one, K.zero_mul, K.add_zero]
          rw [← K.mul_assoc, K.mul_comm v.y (K.neg v.x), K.mul_assoc, K.mul_inv v.y hvy,
              K.mul_one, K.add_neg]
    · have hvy0 : v.y = K.zero := by
        by_cases h : v.y = K.zero
        · exact h
        · exact absurd h hvy
      let f3 : F -> Pt F K := fun s =>
        { x := K.zero, y := K.one, z := s,
          canon := Or.inr (Or.inl ⟨rfl, rfl⟩) }
      let w0 : Pt F K :=
        { x := K.zero, y := K.zero, z := K.one,
          canon := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩) }
      refine ⟨w0 :: K.elems.map f3, ?_, by simp, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨s, _, hs⟩
          have hy : K.one = K.zero := congrArg Pt.y hs
          exact K.one_ne_zero hy
        · exact map_nodup_of_inj (fun a b h => congrArg Pt.z h) K.elems_nodup
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · unfold ortho dot w0; simp [hvz0, hvy0, K.mul_zero, K.zero_mul, K.add_zero]
        · rcases List.mem_map.mp hmem with ⟨s, _, rfl⟩
          unfold ortho dot f3; simp [hvz0, hvy0, K.mul_zero, K.zero_mul, K.add_zero]

/-- **Theorem 2 (Every vertex in `ER(F)` has degree `>= q`):** -/
theorem erGraph_deg_ge {F : Type} (K : FinField F) (v : Pt F K) :
    ∃ nbrs : List (Pt F K), nbrs.Nodup ∧ K.elems.length <= nbrs.length ∧
      ∀ w, w ∈ nbrs -> erAdj K v w := by
  classical
  rcases exists_ortho_pt_count K v with ⟨L, hnd, hlen, hortho⟩
  refine ⟨L.erase v, hnd.erase v, ?_, ?_⟩
  · by_cases hv : v ∈ L
    · have := List.length_erase_of_mem hv
      omega
    · have := List.erase_of_not_mem hv
      rw [this]; omega
  · intro w hw
    have hpair := hnd.mem_erase_iff.mp hw
    exact ⟨fun h => hpair.1 h.symm, hortho w hpair.2⟩

/-- **Generic polarity lower bound (`R(C_4, S_{q^2 + 1}) >= q^2 + q + 2` for any finite field `F_q`):** -/
theorem polarity_lower_bound {F : Type} (K : FinField F) :
    (allPts K).length = K.elems.length * K.elems.length + K.elems.length + 1 ∧
    SimpleGraph_C4Free (erAdj K) ∧
    (∀ v : Pt F K, ∃ nbrs : List (Pt F K),
      nbrs.Nodup ∧ K.elems.length <= nbrs.length ∧ ∀ w, w ∈ nbrs -> erAdj K v w) :=
  ⟨length_allPts K, erGraph_isC4Free K, erGraph_deg_ge K⟩

/-! ### Section 4: Explicit construction of `F_{p^2}` for ALL primes `p >= 2` -/

def IsPrime (p : Nat) : Prop :=
  2 <= p ∧ ∀ d, d ∣ p -> d = 1 ∨ d = p

def IrredQuad (p : Nat) (c d : Int) : Prop :=
  ∀ x : Int, ¬ (p : Int) ∣ x * x - c * x - d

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

def dedupList {α : Type} [DecidableEq α] : List α -> List α
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedupList {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    by_cases h : y ∈ dedupList ys
    · simp only [h, ite_true, ih, List.mem_cons]
      refine ⟨Or.inr, fun h' => ?_⟩
      rcases h' with rfl | hx
      · exact ih.mp h
      · exact hx
    · simp only [h, ite_false, List.mem_cons, ih]

theorem length_dedupList_le {α : Type} [DecidableEq α] (xs : List α) :
    (dedupList xs).length <= xs.length := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
    simp only [dedupList]
    by_cases h : y ∈ dedupList ys
    · simp only [h, ite_true, List.length_cons]; omega
    · simp only [h, ite_false, List.length_cons]; omega

theorem nodup_dedupList {α : Type} [DecidableEq α] (xs : List α) :
    (dedupList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [dedupList]
    by_cases h : y ∈ dedupList ys
    · simp only [h, ite_true]; exact ih
    · simp only [h, ite_false]; exact List.nodup_cons.mpr ⟨h, ih⟩

theorem pigeonhole_fin {p : Nat} (f : Fin p -> Fin p)
    (hni : ∃ a b : Fin p, a ≠ b ∧ f a = f b) :
    ∃ y : Fin p, ∀ x : Fin p, f x ≠ y := by
  have hlen : (dedupList ((List.finRange p).map f)).length < p := by
    rcases hni with ⟨a, b, hab, hfab⟩
    have hnd_lt : ∀ (xs : List (Fin p)),
        a ∈ xs -> b ∈ xs ->
        (dedupList (xs.map f)).length < xs.length := by
      intro xs ha hb
      induction xs with
      | nil => cases ha
      | cons x xs ih =>
        simp only [List.map_cons, dedupList]
        by_cases hmem : f x ∈ dedupList (xs.map f)
        · simp only [hmem, ite_true]
          have hle := length_dedupList_le (xs.map f)
          rw [List.length_map] at hle
          simp only [List.length_cons]; omega
        · simp only [hmem, ite_false, List.length_cons]
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd rfl hab
            · have : f a ∈ dedupList (xs.map f) :=
                mem_dedupList.mpr (List.mem_map.mpr ⟨b, hb', hfab.symm⟩)
              exact absurd this hmem
          · rcases List.mem_cons.mp hb with rfl | hb'
            · have : f b ∈ dedupList (xs.map f) :=
                mem_dedupList.mpr (List.mem_map.mpr ⟨a, ha', hfab⟩)
              exact absurd this hmem
            · exact Nat.succ_lt_succ (ih ha' hb')
    have hres := hnd_lt (List.finRange p) (List.mem_finRange a) (List.mem_finRange b)
    simpa [List.length_finRange] using hres
  have hnot_all : ¬ ∀ y : Fin p, y ∈ dedupList ((List.finRange p).map f) := by
    intro hall
    have hsub : (List.finRange p).length <= (dedupList ((List.finRange p).map f)).length := by
      have hlen_sub : ∀ (xs ys : List (Fin p)), xs.Nodup -> (∀ y, y ∈ xs -> y ∈ ys) -> xs.length <= ys.length := by
        intro xs
        induction xs with
        | nil => intro _ _ _; simp
        | cons x xs ih =>
          intro ys hnd hmem
          have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
          have hxm : x ∈ ys := hmem x (List.mem_cons_self ..)
          have hle := ih (ys.erase x) hxs (fun y hy => by
            have hyne : y ≠ x := fun h => hx (h ▸ hy)
            exact (List.mem_erase_of_ne hyne).mpr (hmem y (List.mem_cons_of_mem x hy)))
          have her := List.length_erase_of_mem hxm
          have hy_pos : 0 < ys.length := List.length_pos_of_mem hxm
          simp only [List.length_cons]; omega
      exact hlen_sub (List.finRange p) _ (List.nodup_finRange p) (fun y _ => hall y)
    rw [List.length_finRange] at hsub
    omega
  rcases Classical.not_forall.mp hnot_all with ⟨y, hy⟩
  refine ⟨y, fun x hfx => hy ?_⟩
  exact mem_dedupList.mpr (List.mem_map.mpr ⟨x, List.mem_finRange x, hfx⟩)

/-- Every prime `p >= 2` admits an irreducible quadratic `x^2 - c*x - d` over `F_p`. -/
theorem exists_irredQuad {p : Nat} (hp : IsPrime p) : ∃ c d : Int, IrredQuad p c d := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨1, 1, ?_⟩
    intro x hx
    rcases hx with ⟨k, hk⟩
    have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hxm with h0 | h1
    · have : x = 2 * (x / 2) := by omega
      rw [this] at hk
      rw [show (2 * (x / 2)) * (2 * (x / 2)) - 1 * (2 * (x / 2)) - 1 =
              2 * (2 * (x / 2) * (x / 2) - (x / 2)) - 1 by
        rw [Int.one_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm (x / 2) (2 * (x / 2)),
            Int.mul_assoc 2 (x / 2)]] at hk
      omega
    · have : x = 2 * (x / 2) + 1 := by omega
      rw [this] at hk
      have hsq : (2 * (x / 2) + 1) * (2 * (x / 2) + 1) =
                 4 * ((x / 2) * (x / 2)) + 4 * (x / 2) + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have h4 : 2 * (x / 2) * (2 * (x / 2)) = 4 * ((x / 2) * (x / 2)) := by
          rw [Int.mul_assoc 2 (x / 2), ← Int.mul_assoc (x / 2) 2, Int.mul_comm (x / 2) 2, Int.mul_assoc, ← Int.mul_assoc]
          rfl
        omega
      rw [hsq] at hk; omega
  · -- Odd prime p >= 3: x -> x^2 mod p is not injective (1^2 = (p-1)^2), so it misses some d!
    have hp3 : 3 <= p := by have := hp.1; omega
    let sq : Fin p -> Fin p := fun x => ⟨(x.val * x.val) % p, Nat.mod_lt _ (by omega)⟩
    have hni : ∃ a b : Fin p, a ≠ b ∧ sq a = sq b := by
      refine ⟨⟨1, by omega⟩, ⟨p - 1, by omega⟩, ?_, ?_⟩
      · intro h
        have hv : 1 = p - 1 := congrArg Fin.val h
        omega
      · apply Fin.ext
        show 1 * 1 % p = (p - 1) * (p - 1) % p
        have h1 : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
          obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
          simp only [Nat.add_sub_cancel]
          change (k + 1) * (k + 1) = (k + 2) * k + 1
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_mul]
          omega
        rw [h1, Nat.mul_add_mod]
    rcases pigeonhole_fin sq hni with ⟨d, hd⟩
    refine ⟨0, (d.val : Int), ?_⟩
    intro x hx
    have hxm_lt : (x % (p : Int)).toNat < p := by
      have hp0 : (0 : Int) < (p : Int) := by omega
      have h1 : 0 <= x % (p : Int) := Int.emod_nonneg x (by omega)
      have h2 : x % (p : Int) < (p : Int) := Int.emod_lt_of_pos x hp0
      omega
    let x0 : Fin p := ⟨(x % (p : Int)).toNat, hxm_lt⟩
    apply hd x0
    apply Fin.ext
    have hdiv : (p : Int) ∣ (x0.val : Int) * (x0.val : Int) - (d.val : Int) := by
      have hxe : (x0.val : Int) = x % (p : Int) := by
        have h1 : 0 <= x % (p : Int) := Int.emod_nonneg x (by omega)
        exact Int.toNat_of_nonneg h1
      rw [hxe]
      rcases hx with ⟨k, hk⟩
      have hq : x = (p : Int) * (x / (p : Int)) + x % (p : Int) := (Int.mul_ediv_add_emod x (p : Int)).symm
      refine ⟨k - (x / (p : Int)) * (x + x % (p : Int)), ?_⟩
      have hsq_diff : x * x - x % (p : Int) * (x % (p : Int)) =
                      (p : Int) * ((x / (p : Int)) * (x + x % (p : Int))) := by
        have hfac : x * x - x % (p : Int) * (x % (p : Int)) =
                    (x - x % (p : Int)) * (x + x % (p : Int)) := by
          rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x (x % (p : Int))]; omega
        rw [hfac, show x - x % (p : Int) = (p : Int) * (x / (p : Int)) by omega, Int.mul_assoc]
      rw [Int.mul_sub]
      omega
    have hnat : ((x0.val * x0.val) % p : Nat) = d.val := by
      rcases hdiv with ⟨k, hk⟩
      have hd_lt : d.val < p := d.isLt
      have hmod : ((x0.val : Int) * (x0.val : Int)) % (p : Int) = (d.val : Int) := by
        have h1 : (x0.val : Int) * (x0.val : Int) = (d.val : Int) + (p : Int) * k := by omega
        rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have h2 : ((x0.val * x0.val % p : Nat) : Int) = (d.val : Int) := by
        rw [Int.natCast_emod, Int.natCast_mul]; exact hmod
      exact Int.ofNat.inj h2
    exact hnat

/-- Elements of `F_{p^2} = F_p[alpha] / (alpha^2 = c*alpha + d)`. -/
structure Fq2 (p : Nat) where
  a : Nat
  b : Nat
  ha : a < p
  hb : b < p

namespace Fq2

theorem ext {p : Nat} {u v : Fq2 p} (ha : u.a = v.a) (hb : u.b = v.b) : u = v := by
  cases u; cases v; simp only at ha hb; subst ha hb; rfl

def ofInt (p : Nat) (hp : 0 < p) (a b : Int) : Fq2 p :=
  { a := (a % (p : Int)).toNat,
    b := (b % (p : Int)).toNat,
    ha := by
      have h1 : 0 <= a % (p : Int) := Int.emod_nonneg a (by omega)
      have h2 : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos a (by omega)
      omega,
    hb := by
      have h1 : 0 <= b % (p : Int) := Int.emod_nonneg b (by omega)
      have h2 : b % (p : Int) < (p : Int) := Int.emod_lt_of_pos b (by omega)
      omega }

theorem ofInt_eq_of_dvd {p : Nat} (hp : 0 < p) {a1 a2 b1 b2 : Int}
    (ha : (p : Int) ∣ a1 - a2) (hb : (p : Int) ∣ b1 - b2) :
    ofInt p hp a1 b1 = ofInt p hp a2 b2 := by
  apply ext
  · show (a1 % (p : Int)).toNat = (a2 % (p : Int)).toNat
    rcases ha with ⟨k, hk⟩
    have h1 : a1 = a2 + (p : Int) * k := by omega
    rw [h1, Int.add_mul_emod_self_left]
  · show (b1 % (p : Int)).toNat = (b2 % (p : Int)).toNat
    rcases hb with ⟨k, hk⟩
    have h1 : b1 = b2 + (p : Int) * k := by omega
    rw [h1, Int.add_mul_emod_self_left]

theorem ofInt_coe {p : Nat} (hp : 0 < p) (u : Fq2 p) :
    ofInt p hp (u.a : Int) (u.b : Int) = u := by
  apply ext
  · show ((u.a : Int) % (p : Int)).toNat = u.a
    rw [Int.emod_eq_of_lt (by omega) (by have := u.ha; omega)]
    rfl
  · show ((u.b : Int) % (p : Int)).toNat = u.b
    rw [Int.emod_eq_of_lt (by omega) (by have := u.hb; omega)]
    rfl

def zero (p : Nat) (hp : 0 < p) : Fq2 p := ⟨0, 0, hp, hp⟩
def one (p : Nat) (hp : 1 < p) : Fq2 p := ⟨1, 0, hp, by omega⟩

def add (p : Nat) (hp : 0 < p) (u v : Fq2 p) : Fq2 p :=
  ofInt p hp ((u.a : Int) + v.a) ((u.b : Int) + v.b)

def neg (p : Nat) (hp : 0 < p) (u : Fq2 p) : Fq2 p :=
  ofInt p hp (-(u.a : Int)) (-(u.b : Int))

def sub (p : Nat) (hp : 0 < p) (u v : Fq2 p) : Fq2 p :=
  ofInt p hp ((u.a : Int) - v.a) ((u.b : Int) - v.b)

def mul (p : Nat) (hp : 0 < p) (c d : Int) (u v : Fq2 p) : Fq2 p :=
  ofInt p hp
    ((u.a : Int) * v.a + d * u.b * v.b)
    ((u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b)

theorem ofInt_a_mod {p : Nat} (hp : 0 < p) (a b : Int) :
    ((ofInt p hp a b).a : Int) = a % (p : Int) := by
  show (((a % (p : Int)).toNat) : Int) = a % (p : Int)
  exact Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))

theorem ofInt_b_mod {p : Nat} (hp : 0 < p) (a b : Int) :
    ((ofInt p hp a b).b : Int) = b % (p : Int) := by
  show (((b % (p : Int)).toNat) : Int) = b % (p : Int)
  exact Int.toNat_of_nonneg (Int.emod_nonneg b (by omega))

theorem dvd_ofInt_a_sub {p : Nat} (hp : 0 < p) (a b : Int) :
    (p : Int) ∣ ((ofInt p hp a b).a : Int) - a := by
  rw [ofInt_a_mod]
  refine ⟨-(a / (p : Int)), ?_⟩
  have hq : a = (p : Int) * (a / (p : Int)) + a % (p : Int) := (Int.mul_ediv_add_emod a (p : Int)).symm
  rw [Int.mul_neg]; omega

theorem dvd_ofInt_b_sub {p : Nat} (hp : 0 < p) (a b : Int) :
    (p : Int) ∣ ((ofInt p hp a b).b : Int) - b := by
  rw [ofInt_b_mod]
  refine ⟨-(b / (p : Int)), ?_⟩
  have hq : b = (p : Int) * (b / (p : Int)) + b % (p : Int) := (Int.mul_ediv_add_emod b (p : Int)).symm
  rw [Int.mul_neg]; omega

theorem add_ofInt {p : Nat} (hp : 0 < p) (a1 b1 a2 b2 : Int) :
    add p hp (ofInt p hp a1 b1) (ofInt p hp a2 b2) = ofInt p hp (a1 + a2) (b1 + b2) := by
  apply ofInt_eq_of_dvd hp
  · have h1 := dvd_ofInt_a_sub hp a1 b1
    have h2 := dvd_ofInt_a_sub hp a2 b2
    have h := Int.dvd_add h1 h2
    have heq : (((ofInt p hp a1 b1).a : Int) - a1) + (((ofInt p hp a2 b2).a : Int) - a2) =
               (((ofInt p hp a1 b1).a : Int) + (ofInt p hp a2 b2).a) - (a1 + a2) := by omega
    rwa [heq] at h
  · have h1 := dvd_ofInt_b_sub hp a1 b1
    have h2 := dvd_ofInt_b_sub hp a2 b2
    have h := Int.dvd_add h1 h2
    have heq : (((ofInt p hp a1 b1).b : Int) - b1) + (((ofInt p hp a2 b2).b : Int) - b2) =
               (((ofInt p hp a1 b1).b : Int) + (ofInt p hp a2 b2).b) - (b1 + b2) := by omega
    rwa [heq] at h

theorem neg_ofInt {p : Nat} (hp : 0 < p) (a b : Int) :
    neg p hp (ofInt p hp a b) = ofInt p hp (-a) (-b) := by
  apply ofInt_eq_of_dvd hp
  · have h := Int.dvd_neg.mpr (dvd_ofInt_a_sub hp a b)
    have heq : -(((ofInt p hp a b).a : Int) - a) = -((ofInt p hp a b).a : Int) - (-a) := by omega
    rwa [heq] at h
  · have h := Int.dvd_neg.mpr (dvd_ofInt_b_sub hp a b)
    have heq : -(((ofInt p hp a b).b : Int) - b) = -((ofInt p hp a b).b : Int) - (-b) := by omega
    rwa [heq] at h

theorem mul_ofInt {p : Nat} (hp : 0 < p) (c d a1 b1 a2 b2 : Int) :
    mul p hp c d (ofInt p hp a1 b1) (ofInt p hp a2 b2) =
    ofInt p hp (a1 * a2 + d * b1 * b2) (a1 * b2 + b1 * a2 + c * b1 * b2) := by
  let x1 : Int := (ofInt p hp a1 b1).a
  let y1 : Int := (ofInt p hp a1 b1).b
  let x2 : Int := (ofInt p hp a2 b2).a
  let y2 : Int := (ofInt p hp a2 b2).b
  rcases dvd_ofInt_a_sub hp a1 b1 with ⟨k1, hk1⟩
  rcases dvd_ofInt_b_sub hp a1 b1 with ⟨l1, hl1⟩
  rcases dvd_ofInt_a_sub hp a2 b2 with ⟨k2, hk2⟩
  rcases dvd_ofInt_b_sub hp a2 b2 with ⟨l2, hl2⟩
  have hx1 : x1 = a1 + (p : Int) * k1 := by omega
  have hy1 : y1 = b1 + (p : Int) * l1 := by omega
  have hx2 : x2 = a2 + (p : Int) * k2 := by omega
  have hy2 : y2 = b2 + (p : Int) * l2 := by omega
  apply ofInt_eq_of_dvd hp
  · show (p : Int) ∣ (x1 * x2 + d * y1 * y2) - (a1 * a2 + d * b1 * b2)
    rw [hx1, hy1, hx2, hy2]
    have hmul_sub : ∀ (u v du dv : Int),
        (u + (p : Int) * du) * (v + (p : Int) * dv) - u * v =
        (p : Int) * (du * v + u * dv + (p : Int) * du * dv) := by
      intro u v du dv
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : (p : Int) * du * v = (p : Int) * (du * v) := Int.mul_assoc ..
      have h2 : u * ((p : Int) * dv) = (p : Int) * (u * dv) := by
        rw [← Int.mul_assoc, Int.mul_comm u (p : Int), Int.mul_assoc]
      have h3 : (p : Int) * du * ((p : Int) * dv) = (p : Int) * ((p : Int) * du * dv) := by
        rw [← Int.mul_assoc, Int.mul_comm ((p : Int) * du) (p : Int), Int.mul_assoc]
      rw [h1, h2, h3, Int.mul_add, Int.mul_add]; omega
    have hA : (p : Int) ∣ (a1 + (p : Int) * k1) * (a2 + (p : Int) * k2) - a1 * a2 :=
      ⟨k1 * a2 + a1 * k2 + (p : Int) * k1 * k2, hmul_sub a1 a2 k1 k2⟩
    have hB : (p : Int) ∣ d * ((b1 + (p : Int) * l1) * (b2 + (p : Int) * l2) - b1 * b2) :=
      Int.dvd_mul_of_dvd_right ⟨l1 * b2 + b1 * l2 + (p : Int) * l1 * l2, hmul_sub b1 b2 l1 l2⟩
    have hsum := Int.dvd_add hA hB
    have heq : ((a1 + (p : Int) * k1) * (a2 + (p : Int) * k2) - a1 * a2) +
               d * ((b1 + (p : Int) * l1) * (b2 + (p : Int) * l2) - b1 * b2) =
               ((a1 + (p : Int) * k1) * (a2 + (p : Int) * k2) + d * (b1 + (p : Int) * l1) * (b2 + (p : Int) * l2)) -
               (a1 * a2 + d * b1 * b2) := by
      rw [Int.mul_sub, Int.mul_assoc d (b1 + _), Int.mul_assoc d b1]; omega
    rwa [heq] at hsum
  · show (p : Int) ∣ (x1 * y2 + y1 * x2 + c * y1 * y2) - (a1 * b2 + b1 * a2 + c * b1 * b2)
    rw [hx1, hy1, hx2, hy2]
    have hmul_sub : ∀ (u v du dv : Int),
        (u + (p : Int) * du) * (v + (p : Int) * dv) - u * v =
        (p : Int) * (du * v + u * dv + (p : Int) * du * dv) := by
      intro u v du dv
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : (p : Int) * du * v = (p : Int) * (du * v) := Int.mul_assoc ..
      have h2 : u * ((p : Int) * dv) = (p : Int) * (u * dv) := by
        rw [← Int.mul_assoc, Int.mul_comm u (p : Int), Int.mul_assoc]
      have h3 : (p : Int) * du * ((p : Int) * dv) = (p : Int) * ((p : Int) * du * dv) := by
        rw [← Int.mul_assoc, Int.mul_comm ((p : Int) * du) (p : Int), Int.mul_assoc]
      rw [h1, h2, h3, Int.mul_add, Int.mul_add]; omega
    have hA : (p : Int) ∣ (a1 + (p : Int) * k1) * (b2 + (p : Int) * l2) - a1 * b2 :=
      ⟨k1 * b2 + a1 * l2 + (p : Int) * k1 * l2, hmul_sub a1 b2 k1 l2⟩
    have hB : (p : Int) ∣ (b1 + (p : Int) * l1) * (a2 + (p : Int) * k2) - b1 * a2 :=
      ⟨l1 * a2 + b1 * k2 + (p : Int) * l1 * k2, hmul_sub b1 a2 l1 k2⟩
    have hC : (p : Int) ∣ c * ((b1 + (p : Int) * l1) * (b2 + (p : Int) * l2) - b1 * b2) :=
      Int.dvd_mul_of_dvd_right ⟨l1 * b2 + b1 * l2 + (p : Int) * l1 * l2, hmul_sub b1 b2 l1 l2⟩
    have hsum := Int.dvd_add (Int.dvd_add hA hB) hC
    have heq : ((a1 + (p : Int) * k1) * (b2 + (p : Int) * l2) - a1 * b2) +
               ((b1 + (p : Int) * l1) * (a2 + (p : Int) * k2) - b1 * a2) +
               c * ((b1 + (p : Int) * l1) * (b2 + (p : Int) * l2) - b1 * b2) =
               ((a1 + (p : Int) * k1) * (b2 + (p : Int) * l2) +
                (b1 + (p : Int) * l1) * (a2 + (p : Int) * k2) +
                c * (b1 + (p : Int) * l1) * (b2 + (p : Int) * l2)) -
               (a1 * b2 + b1 * a2 + c * b1 * b2) := by
      rw [Int.mul_sub, Int.mul_assoc c (b1 + _), Int.mul_assoc c b1]; omega
    rwa [heq] at hsum

/-- Modular inverse mod prime `p` via pigeonhole on `x -> (a * x) mod p`. -/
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
    -- Injective map `Fin p -> Fin p` has image of length `p`, so `y` must be in image!
    have hnd : ((List.finRange p).map f).Nodup := map_nodup_of_inj hinj (List.nodup_finRange p)
    have hmiss : y ∉ (List.finRange p).map f := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, _, hfx⟩
      exact hnone ⟨x, hfx⟩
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

theorem nat_eq_zero_of_dvd_lt {p a : Nat} (hlt : a < p) (hd : (p : Int) ∣ (a : Int)) : a = 0 := by
  have hn : p ∣ a := Int.natCast_dvd_natCast.mp hd
  rcases hn with ⟨k, hk⟩
  cases k with
  | zero => simpa using hk
  | succ k =>
    have : p <= p * (k + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k)
    omega

/-- Norm `N(a + b*alpha) = a^2 + c*a*b - d*b^2` is nonzero mod `p` for every nonzero element. -/
theorem norm_not_dvd {p : Nat} (hp : IsPrime p) {c d : Int} (hirr : IrredQuad p c d)
    (u : Fq2 p) (hu : u ≠ zero p (by have := hp.1; omega)) :
    ¬ (p : Int) ∣ (u.a : Int) * u.a + c * u.a * u.b - d * u.b * u.b := by
  intro hn
  by_cases hb : (p : Int) ∣ (u.b : Int)
  · have hb0 : u.b = 0 := nat_eq_zero_of_dvd_lt u.hb hb
    rw [hb0] at hn
    simp only [Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero] at hn
    have ha : (p : Int) ∣ (u.a : Int) := by
      rcases prime_dvd_mul_int hp hn with h | h
      · exact h
      · exact h
    have ha0 : u.a = 0 := nat_eq_zero_of_dvd_lt u.ha ha
    exact hu (ext ha0 hb0)
  · rcases exists_inv_mod_prime hp hb with ⟨r, hr⟩
    apply hirr (-(u.a : Int) * r)
    have hmul : (p : Int) ∣ ((u.a : Int) * u.a + c * u.a * u.b - d * u.b * u.b) * (r * r) :=
      Int.dvd_mul_of_dvd_left hn
    rcases hr with ⟨m, hm⟩
    have hbr : (u.b : Int) * r = 1 + (p : Int) * m := by omega
    have hdiff : (-(u.a : Int) * r) * (-(u.a : Int) * r) - c * (-(u.a : Int) * r) - d =
                 ((u.a : Int) * u.a + c * u.a * u.b - d * u.b * u.b) * (r * r) -
                 (p : Int) * (c * u.a * r * m - d * (2 * m + (p : Int) * m * m)) := by
      have hbr2 : (u.b : Int) * r * ((u.b : Int) * r) = 1 + (p : Int) * (2 * m + (p : Int) * m * m) := by
        rw [hbr, Int.add_mul, Int.mul_add, Int.mul_add]
        have hpm : (p : Int) * m * ((p : Int) * m) = (p : Int) * ((p : Int) * m * m) := by
          rw [Int.mul_assoc, Int.mul_comm m ((p : Int) * m), ← Int.mul_assoc]
        rw [hpm, Int.mul_add, Int.one_mul, Int.mul_one, Int.one_mul, Int.mul_assoc]
        have h2m : (p : Int) * (2 * m) = (p : Int) * m + (p : Int) * m := by
          rw [Int.two_mul, Int.mul_add]
        omega
      have hsq : d * u.b * u.b * (r * r) = d * ((u.b : Int) * r * ((u.b : Int) * r)) := by
        calc d * u.b * u.b * (r * r)
            = d * ((u.b : Int) * (u.b : Int) * (r * r)) := by simp only [Int.mul_assoc]
          _ = d * ((u.b : Int) * r * ((u.b : Int) * r)) := by
              congr 1
              rw [Int.mul_assoc (u.b : Int) (u.b : Int), ← Int.mul_assoc (u.b : Int) r,
                  Int.mul_comm (u.b : Int) r, Int.mul_assoc r (u.b : Int), ← Int.mul_assoc,
                  Int.mul_comm r (u.b : Int)]
      have hmid : c * u.a * u.b * (r * r) = c * u.a * r * ((u.b : Int) * r) := by
        calc c * u.a * u.b * (r * r)
            = c * u.a * ((u.b : Int) * r * r) := by simp only [Int.mul_assoc]
          _ = c * u.a * (r * ((u.b : Int) * r)) := by
              congr 1
              rw [Int.mul_comm ((u.b : Int) * r) r]
          _ = c * u.a * r * ((u.b : Int) * r) := by rw [← Int.mul_assoc]
      have hfirst : (-(u.a : Int) * r) * (-(u.a : Int) * r) = (u.a : Int) * u.a * (r * r) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
        calc (u.a : Int) * r * ((u.a : Int) * r)
            = (u.a : Int) * (r * ((u.a : Int) * r)) := Int.mul_assoc ..
          _ = (u.a : Int) * ((u.a : Int) * (r * r)) := by
              congr 1
              rw [← Int.mul_assoc r (u.a : Int), Int.mul_comm r (u.a : Int), Int.mul_assoc]
          _ = (u.a : Int) * u.a * (r * r) := (Int.mul_assoc ..).symm
      rw [hfirst, Int.sub_mul, Int.add_mul, hsq, hbr2, hmid, hbr]
      rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg]
      have hc1 : c * u.a * r * ((p : Int) * m) = (p : Int) * (c * u.a * r * m) := by
        rw [← Int.mul_assoc, Int.mul_comm (c * u.a * r) (p : Int), Int.mul_assoc]
      have hd1 : d * ((p : Int) * (2 * m + (p : Int) * m * m)) =
                 (p : Int) * (d * (2 * m + (p : Int) * m * m)) := by
        rw [← Int.mul_assoc, Int.mul_comm d (p : Int), Int.mul_assoc]
      rw [hc1, hd1, Int.mul_assoc c (u.a : Int) r]; omega
    rw [hdiff]
    exact Int.dvd_sub hmul (Int.dvd_mul_right _ _)

/-- Explicit inverse in `F_{p^2}`: `(a + b*alpha)^{-1} = ((a + c*b) - b*alpha) / N(a, b)`. -/
noncomputable def inv {p : Nat} (hp : IsPrime p) {c d : Int} (hirr : IrredQuad p c d)
    (u : Fq2 p) : Fq2 p :=
  let hp0 : 0 < p := by have := hp.1; omega
  let _ : Decidable (u = zero p hp0) := Classical.propDecidable _
  if hu : u = zero p hp0 then zero p hp0
  else
    let n : Int := (u.a : Int) * u.a + c * u.a * u.b - d * u.b * u.b
    let r : Int := Classical.choose (exists_inv_mod_prime hp (norm_not_dvd hp hirr u hu))
    ofInt p hp0 (((u.a : Int) + c * u.b) * r) (-(u.b : Int) * r)

theorem mul_inv {p : Nat} (hp : IsPrime p) {c d : Int} (hirr : IrredQuad p c d)
    (u : Fq2 p) (hu : u ≠ zero p (by have := hp.1; omega)) :
    mul p (by have := hp.1; omega) c d u (inv hp hirr u) = one p (by have := hp.1; omega) := by
  have hp0 : 0 < p := by have := hp.1; omega
  unfold inv
  simp only [hu, dite_false]
  let r : Int := Classical.choose (exists_inv_mod_prime hp (norm_not_dvd hp hirr u hu))
  have hr : (p : Int) ∣ ((u.a : Int) * u.a + c * u.a * u.b - d * u.b * u.b) * r - 1 :=
    Classical.choose_spec (exists_inv_mod_prime hp (norm_not_dvd hp hirr u hu))
  have hlhs : mul p hp0 c d u (ofInt p hp0 (((u.a : Int) + c * u.b) * r) (-(u.b : Int) * r)) =
              mul p hp0 c d (ofInt p hp0 (u.a : Int) (u.b : Int))
                  (ofInt p hp0 (((u.a : Int) + c * u.b) * r) (-(u.b : Int) * r)) := by
    rw [ofInt_coe hp0 u]
  rw [hlhs, mul_ofInt]
  have hone : one p (by have := hp.1; omega) = ofInt p hp0 1 0 := by
    have h1lt : (1 : Int) < (p : Int) := by have := hp.1; omega
    apply ext
    · show 1 = (1 % (p : Int)).toNat
      rw [Int.emod_eq_of_lt (by omega) h1lt]; rfl
    · show 0 = (0 % (p : Int)).toNat
      simp
  rw [hone]
  apply ofInt_eq_of_dvd hp0
  · have heq : (u.a : Int) * (((u.a : Int) + c * u.b) * r) + d * u.b * (-(u.b : Int) * r) - 1 =
               ((u.a : Int) * u.a + c * u.a * u.b - d * u.b * u.b) * r - 1 := by
      rw [← Int.mul_assoc, Int.mul_add, Int.add_mul, Int.sub_mul, Int.add_mul,
          Int.neg_mul, Int.mul_neg,
          ← Int.mul_assoc (d * (u.b : Int)) (u.b : Int) r,
          ← Int.mul_assoc (u.a : Int) c (u.b : Int),
          Int.mul_comm (u.a : Int) c]
      omega
    rw [heq]; exact hr
  · have heq : (u.a : Int) * (-(u.b : Int) * r) + (u.b : Int) * (((u.a : Int) + c * u.b) * r) +
               c * u.b * (-(u.b : Int) * r) - 0 = 0 := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_add,
          Int.add_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.sub_zero,
          Int.mul_comm (u.b : Int) (u.a : Int),
          ← Int.mul_assoc (u.b : Int) c (u.b : Int),
          Int.mul_comm (u.b : Int) c,
          Int.mul_assoc c (u.b : Int) (u.b : Int)]
      omega
    rw [heq]; exact Int.dvd_zero _

/-- List of all `p^2` elements of `Fq2 p`. -/
def elems (p : Nat) : List (Fq2 p) :=
  (List.finRange p).flatMap fun a =>
    (List.finRange p).map fun b =>
      { a := a.val, b := b.val, ha := a.isLt, hb := b.isLt }

theorem length_elems (p : Nat) : (elems p).length = p * p := by
  unfold elems
  rw [length_flatMap_const (List.finRange p) _ p (fun _ => by simp)]
  simp [List.length_finRange]

theorem mem_elems {p : Nat} (u : Fq2 p) : u ∈ elems p := by
  unfold elems
  refine List.mem_flatMap.mpr ⟨⟨u.a, u.ha⟩, List.mem_finRange _, ?_⟩
  refine List.mem_map.mpr ⟨⟨u.b, u.hb⟩, List.mem_finRange _, ?_⟩
  exact ext rfl rfl

theorem nodup_elems (p : Nat) : (elems p).Nodup := by
  unfold elems
  have haux : ∀ (xs : List (Fin p)), xs.Nodup ->
      (xs.flatMap fun a => (List.finRange p).map fun b =>
        (⟨a.val, b.val, a.isLt, b.isLt⟩ : Fq2 p)).Nodup := by
    intro xs hnd
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hxs, ?_⟩
      · exact map_nodup_of_inj (fun b1 b2 h => Fin.ext (congrArg Fq2.b h)) (List.nodup_finRange p)
      · intro u hu1 v hv1 hvu
        subst hvu
        rcases List.mem_map.mp hu1 with ⟨b1, _, rfl⟩
        rcases List.mem_flatMap.mp hv1 with ⟨y, hy, hyu⟩
        rcases List.mem_map.mp hyu with ⟨b2, _, hyeq⟩
        have hxy : y.val = x.val := congrArg Fq2.a hyeq
        exact hx (Fin.ext hxy ▸ hy)
  exact haux (List.finRange p) (List.nodup_finRange p)

/-- Assemble the `FinField` instance for `F_{p^2}`. -/
noncomputable def toFinField {p : Nat} (hp : IsPrime p) {c d : Int} (hirr : IrredQuad p c d) :
    FinField (Fq2 p) :=
  let hp0 : 0 < p := by have := hp.1; omega
  let hp1 : 1 < p := by have := hp.1; omega
  { zero := zero p hp0
    one := one p hp1
    add := add p hp0
    sub := sub p hp0
    neg := neg p hp0
    mul := mul p hp0 c d
    inv := inv hp hirr
    elems := elems p
    elems_nodup := nodup_elems p
    mem_elems := mem_elems
    one_ne_zero := fun h => by have := congrArg Fq2.a h; simp [one, zero] at this
    add_comm := fun u v => by
      apply ext <;> simp [add, ofInt, Int.add_comm]
    add_assoc := fun u v w => by
      have h : ∀ (x y z : Fq2 p), add p hp0 (add p hp0 x y) z = add p hp0 x (add p hp0 y z) := by
        intro x y z
        have hx := (ofInt_coe hp0 x).symm; have hy := (ofInt_coe hp0 y).symm; have hz := (ofInt_coe hp0 z).symm
        calc add p hp0 (add p hp0 x y) z
            = add p hp0 (add p hp0 (ofInt p hp0 x.a x.b) (ofInt p hp0 y.a y.b)) (ofInt p hp0 z.a z.b) := by rw [← hx, ← hy, ← hz]
          _ = ofInt p hp0 ((x.a + y.a) + z.a) ((x.b + y.b) + z.b) := by simp only [add_ofInt]
          _ = ofInt p hp0 (x.a + (y.a + z.a)) (x.b + (y.b + z.b)) := by simp only [Int.add_assoc]
          _ = add p hp0 (ofInt p hp0 x.a x.b) (add p hp0 (ofInt p hp0 y.a y.b) (ofInt p hp0 z.a z.b)) := by simp only [add_ofInt]
          _ = add p hp0 x (add p hp0 y z) := by rw [← hx, ← hy, ← hz]
      exact h u v w
    zero_add := fun u => by
      show ofInt p hp0 (0 + u.a) (0 + u.b) = u
      simp only [Int.zero_add]; exact ofInt_coe hp0 u
    add_zero := fun u => by
      show ofInt p hp0 (u.a + 0) (u.b + 0) = u
      simp only [Int.add_zero]; exact ofInt_coe hp0 u
    add_neg := fun u => by
      have hu := (ofInt_coe hp0 u).symm
      rw [hu, neg_ofInt, add_ofInt]
      simp only [Int.add_right_neg]
      apply ext <;> simp [ofInt, zero]
    sub_eq_add_neg := fun u v => by
      have hu := (ofInt_coe hp0 u).symm; have hv := (ofInt_coe hp0 v).symm
      calc sub p hp0 u v
          = ofInt p hp0 ((u.a : Int) - v.a) ((u.b : Int) - v.b) := rfl
        _ = ofInt p hp0 ((u.a : Int) + (-v.a)) ((u.b : Int) + (-v.b)) := by simp only [Int.sub_eq_add_neg]
        _ = add p hp0 (ofInt p hp0 u.a u.b) (neg p hp0 (ofInt p hp0 v.a v.b)) := by rw [neg_ofInt, add_ofInt]
        _ = add p hp0 u (neg p hp0 v) := by rw [← hu, ← hv]
    mul_comm := fun u v => by
      apply ofInt_eq_of_dvd hp0
      · have : (u.a : Int) * v.a + d * u.b * v.b = (v.a : Int) * u.a + d * v.b * u.b := by
          rw [Int.mul_comm (u.a : Int) v.a, Int.mul_assoc d, Int.mul_comm (u.b : Int) v.b, ← Int.mul_assoc]
        rw [this, Int.sub_self]; exact Int.dvd_zero _
      · have : (u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b =
               (v.a : Int) * u.b + (v.b : Int) * u.a + c * v.b * u.b := by
          rw [Int.mul_comm (u.a : Int) v.b, Int.mul_comm (u.b : Int) v.a,
              Int.add_comm ((v.b : Int) * u.a),
              Int.mul_assoc c, Int.mul_comm (u.b : Int) v.b, ← Int.mul_assoc]
        rw [this, Int.sub_self]; exact Int.dvd_zero _
    mul_assoc := fun u v w => by
      have hu := (ofInt_coe hp0 u).symm; have hv := (ofInt_coe hp0 v).symm; have hw := (ofInt_coe hp0 w).symm
      calc mul p hp0 c d (mul p hp0 c d u v) w
          = mul p hp0 c d (mul p hp0 c d (ofInt p hp0 u.a u.b) (ofInt p hp0 v.a v.b)) (ofInt p hp0 w.a w.b) := by rw [← hu, ← hv, ← hw]
        _ = ofInt p hp0
              (((u.a : Int) * v.a + d * u.b * v.b) * w.a +
                d * ((u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b) * w.b)
              (((u.a : Int) * v.a + d * u.b * v.b) * w.b +
                ((u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b) * w.a +
                c * ((u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b) * w.b) := by simp only [mul_ofInt]
        _ = ofInt p hp0
              ((u.a : Int) * ((v.a : Int) * w.a + d * v.b * w.b) +
                d * u.b * ((v.a : Int) * w.b + (v.b : Int) * w.a + c * v.b * w.b))
              ((u.a : Int) * ((v.a : Int) * w.b + (v.b : Int) * w.a + c * v.b * w.b) +
                (u.b : Int) * ((v.a : Int) * w.a + d * v.b * w.b) +
                c * u.b * ((v.a : Int) * w.b + (v.b : Int) * w.a + c * v.b * w.b)) := by
            apply ofInt_eq_of_dvd hp0
            · have : (((u.a : Int) * v.a + d * u.b * v.b) * w.a +
                      d * ((u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b) * w.b) =
                     ((u.a : Int) * ((v.a : Int) * w.a + d * v.b * w.b) +
                      d * u.b * ((v.a : Int) * w.b + (v.b : Int) * w.a + c * v.b * w.b)) := by
                simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
                have h1 : d * ((u.a : Int) * (v.b * w.b)) = (u.a : Int) * (d * (v.b * w.b)) := by
                  rw [← Int.mul_assoc, Int.mul_comm d (u.a : Int), Int.mul_assoc]
                have h3 : d * (c * ((u.b : Int) * (v.b * w.b))) = d * ((u.b : Int) * (c * (v.b * w.b))) := by
                  congr 1; rw [← Int.mul_assoc, Int.mul_comm c (u.b : Int), Int.mul_assoc]
                rw [h1, h3]; omega
              rw [this, Int.sub_self]; exact Int.dvd_zero _
            · have : (((u.a : Int) * v.a + d * u.b * v.b) * w.b +
                      ((u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b) * w.a +
                      c * ((u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b) * w.b) =
                     ((u.a : Int) * ((v.a : Int) * w.b + (v.b : Int) * w.a + c * v.b * w.b) +
                      (u.b : Int) * ((v.a : Int) * w.a + d * v.b * w.b) +
                      c * u.b * ((v.a : Int) * w.b + (v.b : Int) * w.a + c * v.b * w.b)) := by
                simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
                have h1 : d * ((u.b : Int) * (v.b * w.b)) = (u.b : Int) * (d * (v.b * w.b)) := by
                  rw [← Int.mul_assoc, Int.mul_comm d (u.b : Int), Int.mul_assoc]
                have h2 : c * ((u.a : Int) * (v.b * w.b)) = (u.a : Int) * (c * (v.b * w.b)) := by
                  rw [← Int.mul_assoc, Int.mul_comm c (u.a : Int), Int.mul_assoc]
                have h4 : c * (c * ((u.b : Int) * (v.b * w.b))) = c * ((u.b : Int) * (c * (v.b * w.b))) := by
                  congr 1; rw [← Int.mul_assoc, Int.mul_comm c (u.b : Int), Int.mul_assoc]
                rw [h1, h2, h4]; omega
              rw [this, Int.sub_self]; exact Int.dvd_zero _
        _ = mul p hp0 c d (ofInt p hp0 u.a u.b) (mul p hp0 c d (ofInt p hp0 v.a v.b) (ofInt p hp0 w.a w.b)) := by simp only [mul_ofInt]
        _ = mul p hp0 c d u (mul p hp0 c d v w) := by rw [← hu, ← hv, ← hw]
    one_mul := fun u => by
      show ofInt p hp0 (1 * u.a + d * 0 * u.b) (1 * u.b + 0 * u.a + c * 0 * u.b) = u
      simp only [Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero]
      exact ofInt_coe hp0 u
    mul_one := fun u => by
      show ofInt p hp0 (u.a * 1 + d * u.b * 0) (u.a * 0 + u.b * 1 + c * u.b * 0) = u
      simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
      exact ofInt_coe hp0 u
    zero_mul := fun u => by
      show ofInt p hp0 (0 * u.a + d * 0 * u.b) (0 * u.b + 0 * u.a + c * 0 * u.b) = zero p hp0
      simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
      apply ext <;> simp [ofInt, zero]
    mul_zero := fun u => by
      show ofInt p hp0 (u.a * 0 + d * u.b * 0) (u.a * 0 + u.b * 0 + c * u.b * 0) = zero p hp0
      simp only [Int.mul_zero, Int.add_zero]
      apply ext <;> simp [ofInt, zero]
    mul_add := fun u v w => by
      have hu := (ofInt_coe hp0 u).symm; have hv := (ofInt_coe hp0 v).symm; have hw := (ofInt_coe hp0 w).symm
      calc mul p hp0 c d u (add p hp0 v w)
          = mul p hp0 c d (ofInt p hp0 u.a u.b) (add p hp0 (ofInt p hp0 v.a v.b) (ofInt p hp0 w.a w.b)) := by rw [← hu, ← hv, ← hw]
        _ = ofInt p hp0 ((u.a : Int) * (v.a + w.a) + d * u.b * (v.b + w.b))
                        ((u.a : Int) * (v.b + w.b) + (u.b : Int) * (v.a + w.a) + c * u.b * (v.b + w.b)) := by simp only [add_ofInt, mul_ofInt]
        _ = ofInt p hp0 (((u.a : Int) * v.a + d * u.b * v.b) + ((u.a : Int) * w.a + d * u.b * w.b))
                        (((u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b) +
                         ((u.a : Int) * w.b + (u.b : Int) * w.a + c * u.b * w.b)) := by
            apply ofInt_eq_of_dvd hp0
            · have : (u.a : Int) * (v.a + w.a) + d * u.b * (v.b + w.b) =
                     ((u.a : Int) * v.a + d * u.b * v.b) + ((u.a : Int) * w.a + d * u.b * w.b) := by
                simp only [Int.mul_add]; omega
              rw [this, Int.sub_self]; exact Int.dvd_zero _
            · have : (u.a : Int) * (v.b + w.b) + (u.b : Int) * (v.a + w.a) + c * u.b * (v.b + w.b) =
                     ((u.a : Int) * v.b + (u.b : Int) * v.a + c * u.b * v.b) +
                     ((u.a : Int) * w.b + (u.b : Int) * w.a + c * u.b * w.b) := by
                simp only [Int.mul_add]; omega
              rw [this, Int.sub_self]; exact Int.dvd_zero _
        _ = add p hp0 (mul p hp0 c d (ofInt p hp0 u.a u.b) (ofInt p hp0 v.a v.b))
                      (mul p hp0 c d (ofInt p hp0 u.a u.b) (ofInt p hp0 w.a w.b)) := by simp only [add_ofInt, mul_ofInt]
        _ = add p hp0 (mul p hp0 c d u v) (mul p hp0 c d u w) := by rw [← hu, ← hv, ← hw]
    add_mul := fun u v w => by
      have hu := (ofInt_coe hp0 u).symm; have hv := (ofInt_coe hp0 v).symm; have hw := (ofInt_coe hp0 w).symm
      calc mul p hp0 c d (add p hp0 u v) w
          = mul p hp0 c d (add p hp0 (ofInt p hp0 u.a u.b) (ofInt p hp0 v.a v.b)) (ofInt p hp0 w.a w.b) := by rw [← hu, ← hv, ← hw]
        _ = ofInt p hp0 (((u.a : Int) + v.a) * w.a + d * ((u.b : Int) + v.b) * w.b)
                        (((u.a : Int) + v.a) * w.b + ((u.b : Int) + v.b) * w.a + c * ((u.b : Int) + v.b) * w.b) := by simp only [add_ofInt, mul_ofInt]
        _ = ofInt p hp0 (((u.a : Int) * w.a + d * u.b * w.b) + ((v.a : Int) * w.a + d * v.b * w.b))
                        (((u.a : Int) * w.b + (u.b : Int) * w.a + c * u.b * w.b) +
                         ((v.a : Int) * w.b + (v.b : Int) * w.a + c * v.b * w.b)) := by
            apply ofInt_eq_of_dvd hp0
            · have : ((u.a : Int) + v.a) * w.a + d * ((u.b : Int) + v.b) * w.b =
                     ((u.a : Int) * w.a + d * u.b * w.b) + ((v.a : Int) * w.a + d * v.b * w.b) := by
                simp only [Int.add_mul, Int.mul_add]; omega
              rw [this, Int.sub_self]; exact Int.dvd_zero _
            · have : ((u.a : Int) + v.a) * w.b + ((u.b : Int) + v.b) * w.a + c * ((u.b : Int) + v.b) * w.b =
                     ((u.a : Int) * w.b + (u.b : Int) * w.a + c * u.b * w.b) +
                     ((v.a : Int) * w.b + (v.b : Int) * w.a + c * v.b * w.b) := by
                simp only [Int.add_mul, Int.mul_add]; omega
              rw [this, Int.sub_self]; exact Int.dvd_zero _
        _ = add p hp0 (mul p hp0 c d (ofInt p hp0 u.a u.b) (ofInt p hp0 w.a w.b))
                      (mul p hp0 c d (ofInt p hp0 v.a v.b) (ofInt p hp0 w.a w.b)) := by simp only [add_ofInt, mul_ofInt]
        _ = add p hp0 (mul p hp0 c d u w) (mul p hp0 c d v w) := by rw [← hu, ← hv, ← hw]
    mul_inv := fun u hu => mul_inv hp hirr u hu }

end Fq2

/-! ### Section 5: Main Theorem for ALL prime squares `q = p^2` (`p >= 2` prime) -/

/-- **Main Theorem (Erdos #552, prime-square lower bound `R(C_4, S_{p^4 + 1}) >= p^4 + p^2 + 2`):**
    For ALL primes `p >= 2` (so `q = p * p = 4, 9, 25, 49, 121, ...`), there exists
    a finite field `K` on `Fq2 p` with `q = p^2` elements such that the orthogonal
    polarity graph `ER(K)` on `PG(2, F_{p^2})`:
      1. has exactly `q^2 + q + 1 = p^4 + p^2 + 1` canonical vertices,
      2. is `C_4`-free, and
      3. every vertex has degree `>= q = p^2` (so at most `q^2` non-neighbors,
         hence no complement star `S_{q^2 + 1}`). -/
theorem erdos552_prime_sq_lower_bound {p : Nat} (hp : IsPrime p) :
    ∃ K : FinField (Fq2 p),
      K.elems.length = p * p ∧
      (allPts K).length = (p * p) * (p * p) + (p * p) + 1 ∧
      SimpleGraph_C4Free (erAdj K) ∧
      (∀ v : Pt (Fq2 p) K, ∃ nbrs : List (Pt (Fq2 p) K),
        nbrs.Nodup ∧ p * p <= nbrs.length ∧ ∀ w, w ∈ nbrs -> erAdj K v w) := by
  rcases exists_irredQuad hp with ⟨c, d, hirr⟩
  let K := Fq2.toFinField hp hirr
  have hlen : K.elems.length = p * p := Fq2.length_elems p
  have hpb := polarity_lower_bound K
  refine ⟨K, hlen, ?_, hpb.2.1, ?_⟩
  · rw [hpb.1, hlen]
  · intro v
    rcases hpb.2.2 v with ⟨nbrs, hnd, hdeg, hadj⟩
    exact ⟨nbrs, hnd, hlen ▸ hdeg, hadj⟩

end Erdos552PrimeSq

/-! ### Axiom audit -/

#print axioms Erdos552PrimeSq.erGraph_isC4Free
#print axioms Erdos552PrimeSq.erGraph_deg_ge
#print axioms Erdos552PrimeSq.polarity_lower_bound
#print axioms Erdos552PrimeSq.exists_irredQuad
#print axioms Erdos552PrimeSq.erdos552_prime_sq_lower_bound
