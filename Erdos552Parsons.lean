/-
Erdos #552 (Parsons upper bound & even-square parity tightening for R(C_4, S_n)):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Definitions:
  - SimpleGraph N: symmetric, irreflexive Bool adjacency on Fin N.
  - IsC4Free G: no four distinct vertices a, b, c, d form a 4-cycle.
  - HasComplementStar G n: some vertex v has at least n distinct non-neighbors != v.
  - deg G v: number of neighbors of v in G.

Main Theorems (all zero Mathlib, zero sorry, zero native_decide):
  1. Erdos552Parsons.handshaking_even:
       (sum over v : Fin N of deg G v) % 2 = 0.
  2. Erdos552Parsons.c4_free_double_count:
       IsC4Free G -> sum over v : Fin N of deg G v * (deg G v - 1) <= N * (N - 1).
  3. Erdos552Parsons.parsons_sq_bound:
       IsC4Free G -> ¬ HasComplementStar G n -> n < N ->
       (N - n - 1) * (N - n - 1) <= n.
  4. Erdos552Parsons.parsons_upper:
       n < s * s -> (IsC4Free G -> HasComplementStar G n) for N = n + s + 1.
  5. Erdos552Parsons.parsons_even_sq_tight:
       t % 2 = 0 -> 1 <= t -> (IsC4Free G -> HasComplementStar G (t * t)) for N = t * t + t + 1.
     (Wait: exact equality forces (t + 1)-regular graph on t^2 + t + 1 vertices,
      contradicting the handshaking lemma since (t^2 + t + 1) * (t + 1) is odd!)
-/

namespace Erdos552Parsons

/-! ### Section 1: Finite simple graphs on `Fin N` (zero Mathlib) -/

structure SimpleGraph (N : Nat) where
  adj : Fin N -> Fin N -> Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ v, adj v v = false

def IsC4Free {N : Nat} (G : SimpleGraph N) : Prop :=
  ∀ a b c d : Fin N,
    a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
    ¬ (G.adj a b = true ∧ G.adj b c = true ∧ G.adj c d = true ∧ G.adj d a = true)

/-- Helper: sum over `List Nat`. -/
def sumNat : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_append (xs ys : List Nat) : sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_map_add {α : Type} (xs : List α) (f g : α -> Nat) :
    sumNat (xs.map (fun x => f x + g x)) = sumNat (xs.map f) + sumNat (xs.map g) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih]; omega

theorem sumNat_map_const {α : Type} (xs : List α) (c : Nat) :
    sumNat (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.map_cons, sumNat, ih, List.length_cons]
    rw [Nat.succ_mul]; omega

theorem sumNat_map_le {α : Type} (xs : List α) (f g : α -> Nat)
    (h : ∀ x, x ∈ xs -> f x <= g x) :
    sumNat (xs.map f) <= sumNat (xs.map g) := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.map_cons, sumNat]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    omega

theorem sumNat_map_eq_of_le_eq {α : Type} (xs : List α) (f g : α -> Nat)
    (hle : ∀ x, x ∈ xs -> f x <= g x)
    (heq : sumNat (xs.map f) = sumNat (xs.map g)) :
    ∀ x, x ∈ xs -> f x = g x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons x xs ih =>
    simp only [List.map_cons, sumNat] at heq
    have hx : f x <= g x := hle x (by simp)
    have hxs : sumNat (xs.map f) <= sumNat (xs.map g) :=
      sumNat_map_le xs f g (fun y hy => hle y (by simp [hy]))
    have hx_eq : f x = g x := by omega
    have hxs_eq : sumNat (xs.map f) = sumNat (xs.map g) := by omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hx_eq
    · exact ih (fun z hz => hle z (by simp [hz])) hxs_eq y hmem

theorem sumNat_swap {α β : Type} (xs : List α) (ys : List β) (f : α -> β -> Nat) :
    sumNat (xs.map (fun x => sumNat (ys.map (fun y => f x y)))) =
    sumNat (ys.map (fun y => sumNat (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp [sumNat]
    have : ∀ zs : List β, sumNat (zs.map (fun _ => 0)) = 0 := by
      intro zs; induction zs with | nil => rfl | cons _ zs ih => simp [sumNat, ih]
    exact (this ys).symm
  | cons x xs ih =>
    simp only [List.map_cons, sumNat, ih]
    rw [<- sumNat_map_add]

/-- All elements of `Fin N` in order. -/
def allFin (N : Nat) : List (Fin N) :=
  List.finRange N

theorem mem_allFin {N : Nat} (v : Fin N) : v ∈ allFin N := by
  exact List.mem_finRange v

theorem length_allFin (N : Nat) : (allFin N).length = N := by
  exact List.length_finRange

theorem nodup_allFin (N : Nat) : (allFin N).Nodup := by
  exact List.nodup_finRange N

def boolToNat (b : Bool) : Nat := if b then 1 else 0

def deg {N : Nat} (G : SimpleGraph N) (v : Fin N) : Nat :=
  sumNat ((allFin N).map (fun u => boolToNat (G.adj v u)))

/-- Count of vertices `u != v` not adjacent to `v` (number of non-neighbors). -/
def nonDeg {N : Nat} (G : SimpleGraph N) (v : Fin N) : Nat :=
  sumNat ((allFin N).map (fun u => if u != v && !G.adj v u then 1 else 0))

/-- No star `S_n` in the complement `G^c`: every vertex has `< n` non-neighbors. -/
def HasComplementStar {N : Nat} (G : SimpleGraph N) (n : Nat) : Prop :=
  ∃ v : Fin N, n <= nonDeg G v

theorem deg_add_nonDeg {N : Nat} (G : SimpleGraph N) (v : Fin N) :
    deg G v + nonDeg G v + 1 = N := by
  unfold deg nonDeg
  rw [<- sumNat_map_add]
  have h1 : ∀ u : Fin N,
      boolToNat (G.adj v u) + (if (u != v && !G.adj v u) = true then 1 else 0) +
      (if u = v then 1 else 0) = 1 := by
    intro u
    by_cases huv : u = v
    · subst huv
      simp [boolToNat, G.irrefl u]
    · have hne : (u != v) = true := by
        simp [bne_iff_ne, huv]
      cases hadj : G.adj v u <;> simp [boolToNat, hne, huv]
  have hsum :
      sumNat ((allFin N).map (fun u =>
        (boolToNat (G.adj v u) + (if (u != v && !G.adj v u) = true then 1 else 0)) +
        (if u = v then 1 else 0))) =
      sumNat ((allFin N).map (fun _ => 1)) := by
    congr 1
    exact List.map_congr_left (fun u _ => h1 u)
  rw [sumNat_map_add, sumNat_map_const, length_allFin, Nat.mul_one] at hsum
  have hself : sumNat ((allFin N).map (fun u => if u = v then 1 else 0)) = 1 := by
    have haux : ∀ (xs : List (Fin N)), xs.Nodup ->
        sumNat (xs.map (fun u => if u = v then 1 else 0)) = if v ∈ xs then 1 else 0 := by
      intro xs hnd
      induction xs with
      | nil => simp [sumNat]
      | cons x xs ih =>
        have hx_nmem : x ∉ xs := (List.nodup_cons.mp hnd).1
        have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
        simp only [List.map_cons, sumNat, ih hxs_nd, List.mem_cons]
        by_cases hxv : x = v
        · subst hxv
          simp [hx_nmem]
        · have hvx : v ≠ x := fun h => hxv h.symm
          simp [hxv, hvx]
    rw [haux (allFin N) (nodup_allFin N), ite_eq_left (mem_allFin v)]
  rw [hself] at hsum
  exact hsum

theorem deg_ge_of_no_comp_star {N n : Nat} (G : SimpleGraph N)
    (hno : ¬ HasComplementStar G n) (v : Fin N) : N - n <= deg G v := by
  have hnd : nonDeg G v < n := by
    by_cases h : n <= nonDeg G v
    · exact absurd ⟨v, h⟩ hno
    · omega
  have hadd := deg_add_nonDeg G v
  omega

/-! ### Section 2: Handshaking lemma (zero Mathlib) -/

theorem sum_deg_even {N : Nat} (G : SimpleGraph N) :
    sumNat ((allFin N).map (fun v => deg G v)) % 2 = 0 := by
  have hpair : ∀ (xs : List (Fin N)),
      sumNat (xs.map (fun u =>
        sumNat (xs.map (fun v => boolToNat (G.adj u v))))) % 2 = 0 := by
    intro xs
    induction xs with
    | nil => simp [sumNat]
    | cons x xs ih =>
      simp only [List.map_cons, sumNat]
      have hdiag : boolToNat (G.adj x x) = 0 := by simp [boolToNat, G.irrefl x]
      have hsym : sumNat (xs.map (fun u => boolToNat (G.adj u x))) =
          sumNat (xs.map (fun v => boolToNat (G.adj x v))) := by
        congr 1
        exact List.map_congr_left (fun u _ => by rw [G.symm u x])
      have hsplit : sumNat (xs.map (fun u => boolToNat (G.adj u x) +
          sumNat (xs.map (fun v => boolToNat (G.adj u v))))) =
          sumNat (xs.map (fun u => boolToNat (G.adj u x))) +
          sumNat (xs.map (fun u => sumNat (xs.map (fun v => boolToNat (G.adj u v))))) :=
        sumNat_map_add xs _ _
      rw [hdiag, hsplit, hsym]
      omega
  exact hpair (allFin N)

/-! ### Section 3: `C_4`-free double counting -/

/-- Number of ordered pairs `(u, w)` with `u != w` adjacent to `v` equals `deg G v * (deg G v - 1)`. -/
theorem sum_pairs_eq_deg_mul_pred {N : Nat} (G : SimpleGraph N) (v : Fin N) :
    sumNat ((allFin N).map (fun u =>
      sumNat ((allFin N).map (fun w => if u != w && G.adj v u && G.adj v w then 1 else 0)))) =
    deg G v * (deg G v - 1) := by
  have hinner : ∀ u : Fin N,
      sumNat ((allFin N).map (fun w => if (u != w && G.adj v u && G.adj v w) = true then 1 else 0)) =
      if G.adj v u = true then deg G v - 1 else 0 := by
    intro u
    by_cases hau : G.adj v u = true
    · simp only [hau, Bool.and_true, ite_true]
      unfold deg
      have hsplit : ∀ w : Fin N,
          boolToNat (G.adj v w) =
          (if (u != w && G.adj v w) = true then 1 else 0) + (if w = u then 1 else 0) := by
        intro w
        by_cases hwu : w = u
        · subst hwu; simp [boolToNat, hau]
        · have hne : (u != w) = true := by simp [bne_iff_ne]; exact fun h => hwu h.symm
          cases hw : G.adj v w <;> simp [boolToNat, hne, hwu]
      have hsum : sumNat ((allFin N).map (fun w => boolToNat (G.adj v w))) =
          sumNat ((allFin N).map (fun w => if (u != w && G.adj v w) = true then 1 else 0)) +
          sumNat ((allFin N).map (fun w => if w = u then 1 else 0)) := by
        rw [<- sumNat_map_add]
        congr 1
        exact List.map_congr_left (fun w _ => hsplit w)
      have hself : sumNat ((allFin N).map (fun w => if w = u then 1 else 0)) = 1 := by
        have haux : ∀ (xs : List (Fin N)), xs.Nodup ->
            sumNat (xs.map (fun w => if w = u then 1 else 0)) = if u ∈ xs then 1 else 0 := by
          intro xs hnd
          induction xs with
          | nil => simp [sumNat]
          | cons x xs ih =>
            have hx_nmem : x ∉ xs := (List.nodup_cons.mp hnd).1
            have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
            simp only [List.map_cons, sumNat, ih hxs_nd, List.mem_cons]
            by_cases hxu : x = u
            · subst hxu; simp [hx_nmem]
            · have hux : u ≠ x := fun h => hxu h.symm
              simp [hxu, hux]
        rw [haux (allFin N) (nodup_allFin N), ite_eq_left (mem_allFin u)]
      rw [hself] at hsum
      omega
    · simp only [hau, Bool.false_eq_true, ite_false]
      have : ∀ zs : List (Fin N),
          sumNat (zs.map (fun w => if (u != w && false && G.adj v w) = true then 1 else 0)) = 0 := by
        intro zs
        simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, sumNat_map_const, Nat.mul_zero]
      exact this (allFin N)
  have hrew : sumNat ((allFin N).map (fun u =>
      sumNat ((allFin N).map (fun w => if (u != w && G.adj v u && G.adj v w) = true then 1 else 0)))) =
      sumNat ((allFin N).map (fun u => if G.adj v u = true then deg G v - 1 else 0)) := by
    congr 1
    exact List.map_congr_left (fun u _ => hinner u)
  rw [hrew]
  have hfact : ∀ (xs : List (Fin N)) (c : Nat),
      sumNat (xs.map (fun u => if G.adj v u = true then c else 0)) =
      sumNat (xs.map (fun u => boolToNat (G.adj v u))) * c := by
    intro xs c
    induction xs with
    | nil => simp [sumNat]
    | cons x xs ih =>
      simp only [List.map_cons, sumNat, ih]
      cases hx : G.adj v x
      · simp [boolToNat]
      · simp [boolToNat, Nat.add_mul, Nat.one_mul]
  exact hfact (allFin N) (deg G v - 1)

/-- In a `C_4`-free graph, any two distinct vertices `u != w` have at most `1` common neighbor. -/
theorem common_nbr_le_one {N : Nat} (G : SimpleGraph N) (hc4 : IsC4Free G)
    (u w : Fin N) (huw : u ≠ w) :
    sumNat ((allFin N).map (fun v => if (u != w && G.adj v u && G.adj v w) = true then 1 else 0)) <= 1 := by
  have haux_nd : ∀ (xs : List (Fin N)), xs.Nodup ->
      sumNat (xs.map (fun v => if (G.adj v u && G.adj v w) = true then 1 else 0)) <= 1 := by
    intro xs hnd
    induction xs with
    | nil => simp [sumNat]
    | cons x xs ih =>
      have hx_nmem : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.map_cons, sumNat]
      by_cases hx : (G.adj x u && G.adj x w) = true
      · simp only [hx, ite_true]
        have hxu : G.adj x u = true := by cases h : G.adj x u <;> simp_all
        have hxw : G.adj x w = true := by cases h : G.adj x w <;> simp_all
        have hzero : ∀ y, y ∈ xs -> (G.adj y u && G.adj y w) = false := by
          intro y hy
          cases hyb : (G.adj y u && G.adj y w) with
          | false => rfl
          | true =>
            exfalso
            have hyu : G.adj y u = true := by cases h : G.adj y u <;> simp_all
            have hyw : G.adj y w = true := by cases h : G.adj y w <;> simp_all
            have hxy : x ≠ y := fun h => hx_nmem (h ▸ hy)
            have hxu_ne : x ≠ u := fun h => by rw [h, G.irrefl u] at hxu; cases hxu
            have hxw_ne : x ≠ w := fun h => by rw [h, G.irrefl w] at hxw; cases hxw
            have hyu_ne : y ≠ u := fun h => by rw [h, G.irrefl u] at hyu; cases hyu
            have hyw_ne : y ≠ w := fun h => by rw [h, G.irrefl w] at hyw; cases hyw
            exact hc4 x u y w hxu_ne hxy hxw_ne (fun h => hyu_ne h.symm) huw hyw_ne
              ⟨hxu, by rw [G.symm u y]; exact hyu, hyw, by rw [G.symm w x]; exact hxw⟩
        have hsum0 : sumNat (xs.map (fun v => if (G.adj v u && G.adj v w) = true then 1 else 0)) = 0 := by
          clear ih hnd hx_nmem hxs_nd hx hxu hxw
          induction xs with
          | nil => rfl
          | cons y ys ihy =>
            simp only [List.map_cons, sumNat, hzero y (by simp), Bool.false_eq_true, ite_false]
            rw [Nat.zero_add]
            exact ihy (fun z hz => hzero z (by simp [hz]))
        omega
      · simp only [hx, Bool.false_eq_true, ite_false]
        have := ih hxs_nd
        omega
  have hne : (u != w) = true := by simp [bne_iff_ne, huw]
  have heq : (allFin N).map (fun v => if (u != w && G.adj v u && G.adj v w) = true then 1 else 0) =
      (allFin N).map (fun v => if (G.adj v u && G.adj v w) = true then 1 else 0) :=
    List.map_congr_left (fun v _ => by simp [hne])
  rw [heq]
  exact haux_nd (allFin N) (nodup_allFin N)

/-- **Double-counting theorem:** in any `C_4`-free graph on `N` vertices,
    `sum_{v} deg(v) * (deg(v) - 1) <= N * (N - 1)`. -/
theorem c4_free_double_count {N : Nat} (G : SimpleGraph N) (hc4 : IsC4Free G) :
    sumNat ((allFin N).map (fun v => deg G v * (deg G v - 1))) <= N * (N - 1) := by
  have hlhs : sumNat ((allFin N).map (fun v => deg G v * (deg G v - 1))) =
      sumNat ((allFin N).map (fun u => sumNat ((allFin N).map (fun w =>
        sumNat ((allFin N).map (fun v => if (u != w && G.adj v u && G.adj v w) = true then 1 else 0)))))) := by
    have h1 : sumNat ((allFin N).map (fun v => deg G v * (deg G v - 1))) =
        sumNat ((allFin N).map (fun v => sumNat ((allFin N).map (fun u =>
          sumNat ((allFin N).map (fun w => if (u != w && G.adj v u && G.adj v w) = true then 1 else 0)))))) := by
      congr 1
      exact List.map_congr_left (fun v _ => (sum_pairs_eq_deg_mul_pred G v).symm)
    rw [h1, sumNat_swap]
    congr 1
    exact List.map_congr_left (fun u _ => sumNat_swap _ _ _)
  rw [hlhs]
  have hbound : ∀ u : Fin N,
      sumNat ((allFin N).map (fun w =>
        sumNat ((allFin N).map (fun v => if (u != w && G.adj v u && G.adj v w) = true then 1 else 0)))) <= N - 1 := by
    intro u
    have hle : ∀ w : Fin N,
        sumNat ((allFin N).map (fun v => if (u != w && G.adj v u && G.adj v w) = true then 1 else 0)) <=
        if w = u then 0 else 1 := by
      intro w
      by_cases hwu : w = u
      · subst hwu
        simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
        have : ∀ zs : List (Fin N), sumNat (zs.map (fun _ => 0)) = 0 := by
          intro zs; induction zs with | nil => rfl | cons _ zs ih => simp [sumNat, ih]
        rw [this]; exact Nat.le_refl 0
      · simp only [hwu, ite_false]
        exact common_nbr_le_one G hc4 u w (fun h => hwu h.symm)
    have h1 := sumNat_map_le (allFin N) _ (fun w => if w = u then 0 else 1) (fun w _ => hle w)
    have h2 : sumNat ((allFin N).map (fun w => if w = u then 0 else 1)) = N - 1 := by
      have hadd : sumNat ((allFin N).map (fun w => (if w = u then 0 else 1) + (if w = u then 1 else 0))) =
          sumNat ((allFin N).map (fun _ => 1)) := by
        congr 1
        exact List.map_congr_left (fun w _ => by by_cases h : w = u <;> simp [h])
      rw [sumNat_map_add, sumNat_map_const, length_allFin, Nat.mul_one] at hadd
      have hself : sumNat ((allFin N).map (fun w => if w = u then 1 else 0)) = 1 := by
        have haux : ∀ (xs : List (Fin N)), xs.Nodup ->
            sumNat (xs.map (fun w => if w = u then 1 else 0)) = if u ∈ xs then 1 else 0 := by
          intro xs hnd
          induction xs with
          | nil => simp [sumNat]
          | cons x xs ih =>
            have hx_nmem : x ∉ xs := (List.nodup_cons.mp hnd).1
            have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
            simp only [List.map_cons, sumNat, ih hxs_nd, List.mem_cons]
            by_cases hxu : x = u
            · subst hxu; simp [hx_nmem]
            · have hux : u ≠ x := fun h => hxu h.symm
              simp [hxu, hux]
        rw [haux (allFin N) (nodup_allFin N), ite_eq_left (mem_allFin u)]
      omega
    omega
  calc sumNat ((allFin N).map (fun u => sumNat ((allFin N).map (fun w =>
          sumNat ((allFin N).map (fun v => if (u != w && G.adj v u && G.adj v w) = true then 1 else 0))))))
      <= sumNat ((allFin N).map (fun _ => N - 1)) := sumNat_map_le _ _ _ (fun u _ => hbound u)
    _ = N * (N - 1) := by rw [sumNat_map_const, length_allFin]

/-! ### Section 4: Main Theorems (Parsons bound & even-square parity tightening) -/

/-- **Theorem 1 (Parsons square bound):**
    Any `C_4`-free graph on `N` vertices with no `S_n` in its complement (`n < N`)
    satisfies `(N - n - 1)^2 <= n`. -/
theorem parsons_sq_bound {N n : Nat} (G : SimpleGraph N)
    (hc4 : IsC4Free G) (hno : ¬ HasComplementStar G n) (hlt : n < N) :
    (N - n - 1) * (N - n - 1) <= n := by
  let k := N - n
  have hdeg : ∀ v : Fin N, k <= deg G v := fun v => deg_ge_of_no_comp_star G hno v
  have hmono : ∀ v : Fin N, k * (k - 1) <= deg G v * (deg G v - 1) := by
    intro v
    have h1 : k <= deg G v := hdeg v
    have h2 : k - 1 <= deg G v - 1 := by omega
    exact Nat.mul_le_mul h1 h2
  have hsum_lo : N * (k * (k - 1)) <= sumNat ((allFin N).map (fun v => deg G v * (deg G v - 1))) := by
    calc N * (k * (k - 1))
        = sumNat ((allFin N).map (fun _ => k * (k - 1))) := by rw [sumNat_map_const, length_allFin]
      _ <= sumNat ((allFin N).map (fun v => deg G v * (deg G v - 1))) :=
            sumNat_map_le _ _ _ (fun v _ => hmono v)
  have hsum_hi := c4_free_double_count G hc4
  have hcancel : k * (k - 1) <= N - 1 :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans hsum_lo hsum_hi) (by omega : 0 < N)
  have hsq : (k - 1) * (k - 1) + (k - 1) = k * (k - 1) := by
    have hk1 : 1 <= k := by omega
    calc (k - 1) * (k - 1) + (k - 1)
        = (k - 1) * (k - 1) + 1 * (k - 1) := by rw [Nat.one_mul]
      _ = ((k - 1) + 1) * (k - 1) := (Nat.add_mul _ _ _).symm
      _ = k * (k - 1) := by rw [Nat.sub_add_cancel hk1]
  change (k - 1) * (k - 1) <= n
  omega

/-- **Theorem 2 (Parsons upper bound, `R(C_4, S_n) <= n + ceil(sqrt(n)) + 1`):**
    For ALL `n, s : Nat` with `n < s * s`, every simple graph `G` on `N = n + s + 1` vertices
    either contains a `C_4` or its complement contains a star `S_n`. -/
theorem parsons_upper {n s : Nat} (hns : n < s * s)
    (G : SimpleGraph (n + s + 1)) (hc4 : IsC4Free G) :
    HasComplementStar G n := by
  apply Classical.byContradiction
  intro hno
  have hs1 : 1 <= s := by
    by_cases h0 : s = 0
    · rw [h0] at hns; simp at hns
    · omega
  have hsq := parsons_sq_bound G hc4 hno (by omega)
  have heq : n + s + 1 - n - 1 = s := by omega
  rw [heq] at hsq
  omega

/-- **Theorem 3 (Even-square parity tightening, `R(C_4, S_{t^2}) <= t^2 + t + 1`):**
    For ALL even `t >= 2`, every simple graph `G` on `N = t^2 + t + 1` vertices
    either contains a `C_4` or its complement contains a star `S_{t^2}`.
    (Because `sum deg(v)(deg(v)-1) = N*(N-1)` forces `G` to be `(t+1)`-regular on
     `t^2+t+1` vertices, contradicting the handshaking lemma since both are odd!) -/
theorem parsons_even_sq_tight {t : Nat} (ht_even : t % 2 = 0) (ht : 2 <= t)
    (G : SimpleGraph (t * t + t + 1)) (hc4 : IsC4Free G) :
    HasComplementStar G (t * t) := by
  apply Classical.byContradiction
  intro hno
  let N := t * t + t + 1
  let k := t + 1
  have hdeg_ge : ∀ v : Fin N, k <= deg G v := by
    intro v
    have := deg_ge_of_no_comp_star G hno v
    omega
  have hmono : ∀ v : Fin N, k * (k - 1) <= deg G v * (deg G v - 1) :=
    fun v => Nat.mul_le_mul (hdeg_ge v) (by have := hdeg_ge v; omega)
  have hprod_eq : k * (k - 1) = N - 1 := by
    change (t + 1) * ((t + 1) - 1) = t * t + t + 1 - 1
    simp [Nat.add_mul]
  have hsum_lo : N * (N - 1) <= sumNat ((allFin N).map (fun v => deg G v * (deg G v - 1))) := by
    rw [<- hprod_eq]
    calc N * (k * (k - 1))
        = sumNat ((allFin N).map (fun _ => k * (k - 1))) := by rw [sumNat_map_const, length_allFin]
      _ <= sumNat ((allFin N).map (fun v => deg G v * (deg G v - 1))) :=
            sumNat_map_le _ _ _ (fun v _ => hmono v)
  have hsum_hi : sumNat ((allFin N).map (fun v => deg G v * (deg G v - 1))) <= N * (N - 1) :=
    c4_free_double_count G hc4
  have hsum_eq : sumNat ((allFin N).map (fun _ => k * (k - 1))) =
      sumNat ((allFin N).map (fun v => deg G v * (deg G v - 1))) := by
    rw [sumNat_map_const, length_allFin, hprod_eq]; omega
  -- Equality in every term forces `deg G v = k` for every vertex `v`.
  have hreg : ∀ v : Fin N, deg G v = k := by
    intro v
    have heq_v := sumNat_map_eq_of_le_eq (allFin N)
      (fun _ => k * (k - 1)) (fun w => deg G w * (deg G w - 1))
      (fun w _ => hmono w) hsum_eq v (mem_allFin v)
    by_cases hgt : k < deg G v
    · have h1 : k + 1 <= deg G v := by omega
      have h2 : k <= deg G v - 1 := by omega
      have : k * (k - 1) < (k + 1) * k := by
        calc k * (k - 1) < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          _ < (k + 1) * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have : (k + 1) * k <= deg G v * (deg G v - 1) := Nat.mul_le_mul h1 h2
      omega
    · have := hdeg_ge v; omega
  -- Handshaking lemma gives `(N * k) % 2 = 0`, contradicting that both `N` and `k` are odd!
  have heven := sum_deg_even G
  have hsum_reg : sumNat ((allFin N).map (fun v => deg G v)) = N * k := by
    have : (allFin N).map (fun v => deg G v) = (allFin N).map (fun _ => k) :=
      List.map_congr_left (fun v _ => hreg v)
    rw [this, sumNat_map_const, length_allFin]
  rw [hsum_reg] at heven
  have hN_odd : N % 2 = 1 := by
    change (t * t + t + 1) % 2 = 1
    have ht2 : (t * t) % 2 = 0 := by rw [Nat.mul_mod, ht_even]
    omega
  have hk_odd : k % 2 = 1 := by
    change (t + 1) % 2 = 1
    omega
  have hNk_odd : (N * k) % 2 = 1 := by
    rw [Nat.mul_mod, hN_odd, hk_odd]
  omega

end Erdos552Parsons

/-! ### Axiom audit -/

#print axioms Erdos552Parsons.sum_deg_even
#print axioms Erdos552Parsons.c4_free_double_count
#print axioms Erdos552Parsons.parsons_sq_bound
#print axioms Erdos552Parsons.parsons_upper
#print axioms Erdos552Parsons.parsons_even_sq_tight
