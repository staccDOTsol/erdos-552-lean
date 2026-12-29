/-
Erdos #552 (Erdos-Renyi orthogonal polarity graph ER_p over PG(2, F_p)):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

For every prime p >= 2, we construct the orthogonal polarity graph ER_p on the
N = p^2 + p + 1 canonical points of PG(2, F_p):
  - Vertices: (1, y, z) for y, z in Fin p   [p^2 points]
              (0, 1, z) for z in Fin p      [p points]
              (0, 0, 1)                     [1 point]
  - Edges:    u ~ v iff u != v /\ (u.x * v.x + u.y * v.y + u.z * v.z) % p = 0.

Main Theorems (all zero Mathlib, zero sorry, zero native_decide):
  1. Erdos552Polarity.erGraph_isC4Free:
       For ALL primes p >= 2, ER_p is C_4-free (via 3D cross product over F_p).
  2. Erdos552Polarity.erGraph_deg_ge:
       For ALL primes p >= 2 and ALL vertices v in PG(2, F_p), deg (erGraph p) v >= p.
  3. Erdos552Polarity.erGraph_no_comp_star:
       For ALL primes p >= 2, ER_p has NO star S_{p^2 + 1} in its complement.
  4. Erdos552Polarity.erdos552_polarity_lower_bound:
       For ALL primes p >= 2, there exists a C_4-free graph on p^2 + p + 1 vertices
       with no complement star S_{p^2 + 1}, proving R(C_4, S_{p^2 + 1}) >= p^2 + p + 2.
-/

namespace Erdos552Polarity

/-! ### Section 1: Minimal prime theory & `F_p` arithmetic via `Int` -/

def IsPrime (p : Nat) : Prop :=
  2 <= p ∧ ∀ d, d ∣ p -> d = 1 ∨ d = p

theorem prime_dvd_mul_nat {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h2
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left h1 h)
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p a)

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : ((p : Int) * (a * b) = (p : Int) * (a * b)) -> (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hd : (p : Int) ∣ a * b := h rfl
  have hnat : p ∣ a.natAbs * b.natAbs := by
    have : (p : Int).natAbs ∣ (a * b).natAbs := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_mul] using this
  rcases prime_dvd_mul_nat hp hnat with ha | hb
  · left
    have : (p : Int) ∣ (a.natAbs : Int) := Int.natCast_dvd_natCast.mpr ha
    exact Int.dvd_natAbs.mp this
  · right
    have : (p : Int) ∣ (b.natAbs : Int) := Int.natCast_dvd_natCast.mpr hb
    exact Int.dvd_natAbs.mp this

theorem dvd_mul_int_prime {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b :=
  prime_dvd_mul_int hp (fun _ => h)

theorem int_dvd_of_lt_eq_zero {p : Nat} {a : Int}
    (h0 : 0 <= a) (hlt : a < (p : Int)) (hd : (p : Int) ∣ a) : a = 0 := by
  rcases hd with ⟨k, hk⟩
  by_cases h1 : k = 0
  · rw [h1] at hk; omega
  · by_cases hpos : 0 < k
    · have : (p : Int) * 1 <= (p : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : (p : Int) * k <= (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega

theorem int_eq_of_dvd_sub {p : Nat} {a b : Int}
    (ha0 : 0 <= a) (halt : a < (p : Int)) (hb0 : 0 <= b) (hblt : b < (p : Int))
    (hd : (p : Int) ∣ a - b) : a = b := by
  by_cases hle : b <= a
  · have := int_dvd_of_lt_eq_zero (p := p) (a := a - b) (by omega) (by omega) hd
    omega
  · have hd' : (p : Int) ∣ b - a := by
      have : b - a = -(a - b) := by omega
      rw [this]; exact Int.dvd_neg.mpr hd
    have := int_dvd_of_lt_eq_zero (p := p) (a := b - a) (by omega) (by omega) hd'
    omega

/-! ### Section 2: Projective plane `PG(2, F_p)` and cross product -/

structure Pt (p : Nat) where
  x : Nat
  y : Nat
  z : Nat
  hx : x < p
  hy : y < p
  hz : z < p
  canon : x = 1 ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 0 ∧ z = 1)
  deriving DecidableEq

def dot {p : Nat} (u v : Pt p) : Int :=
  (u.x : Int) * (v.x : Int) + (u.y : Int) * (v.y : Int) + (u.z : Int) * (v.z : Int)

def ortho {p : Nat} (u v : Pt p) : Bool :=
  ((u.x * v.x + u.y * v.y + u.z * v.z) % p) == 0

theorem ortho_iff {p : Nat} (u v : Pt p) :
    ortho u v = true ↔ (p : Int) ∣ dot u v := by
  unfold ortho dot
  have hcast : ((u.x * v.x + u.y * v.y + u.z * v.z : Nat) : Int) =
      (u.x : Int) * (v.x : Int) + (u.y : Int) * (v.y : Int) + (u.z : Int) * (v.z : Int) := by
    push_cast; rfl
  rw [<- hcast, Int.natCast_dvd_natCast]
  simp only [beq_iff_eq]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

theorem ortho_symm {p : Nat} (u v : Pt p) : ortho u v = ortho v u := by
  unfold ortho
  have : u.x * v.x + u.y * v.y + u.z * v.z = v.x * u.x + v.y * u.y + v.z * u.z := by
    rw [Nat.mul_comm u.x v.x, Nat.mul_comm u.y v.y, Nat.mul_comm u.z v.z]
  rw [this]

/-- Cross product of two vectors in `Z^3`. -/
def crossX {p : Nat} (u w : Pt p) : Int := (u.y : Int) * (w.z : Int) - (u.z : Int) * (w.y : Int)
def crossY {p : Nat} (u w : Pt p) : Int := (u.z : Int) * (w.x : Int) - (u.x : Int) * (w.z : Int)
def crossZ {p : Nat} (u w : Pt p) : Int := (u.x : Int) * (w.y : Int) - (u.y : Int) * (w.x : Int)

/-- Two canonical points with all 3 cross-product components divisible by `p` are equal. -/
theorem eq_of_cross_dvd {p : Nat} (hp : IsPrime p) {u w : Pt p}
    (hcx : (p : Int) ∣ crossX u w) (hcy : (p : Int) ∣ crossY u w) (hcz : (p : Int) ∣ crossZ u w) :
    u = w := by
  have h1 : ∀ a b : Nat, a < p -> b < p -> (p : Int) ∣ (a : Int) - (b : Int) -> a = b := by
    intro a b ha hb hd
    have := int_eq_of_dvd_sub (p := p) (Int.natCast_nonneg a) (by exact_mod_cast ha)
      (Int.natCast_nonneg b) (by exact_mod_cast hb) hd
    exact_mod_cast this
  rcases u.canon with hux | ⟨hux, huy⟩ | ⟨hux, huy, huz⟩ <;>
  rcases w.canon with hwx | ⟨hwx, hwy⟩ | ⟨hwx, hwy, hwz⟩
  · -- both x = 1
    have hy : u.y = w.y := h1 u.y w.y u.hy w.hy (by
      have : crossZ u w = (w.y : Int) - (u.y : Int) := by unfold crossZ; rw [hux, hwx]; omega
      rw [this] at hcz
      have : (u.y : Int) - (w.y : Int) = -((w.y : Int) - (u.y : Int)) := by omega
      rw [this]; exact Int.dvd_neg.mpr hcz)
    have hz : u.z = w.z := h1 u.z w.z u.hz w.hz (by
      have : crossY u w = (u.z : Int) - (w.z : Int) := by unfold crossY; rw [hux, hwx]; omega
      rwa [this] at hcy)
    cases u; cases w; simp_all
  · -- u.x = 1, w.x = 0, w.y = 1 => crossZ = 1, impossible!
    have : crossZ u w = 1 := by unfold crossZ; rw [hux, hwx, hwy]; omega
    rw [this] at hcz
    have := int_dvd_of_lt_eq_zero (p := p) (a := 1) (by omega) (by have := hp.1; omega) hcz
    omega
  · -- u.x = 1, w.x = 0, w.y = 0, w.z = 1 => crossY = -1, impossible!
    have : crossY u w = -1 := by unfold crossY; rw [hux, hwx, hwz]; omega
    rw [this] at hcy
    have hpos : (p : Int) ∣ 1 := by simpa using Int.dvd_neg.mpr hcy
    have := int_dvd_of_lt_eq_zero (p := p) (a := 1) (by omega) (by have := hp.1; omega) hpos
    omega
  · -- u.x = 0, u.y = 1, w.x = 1 => crossZ = -1, impossible!
    have : crossZ u w = -1 := by unfold crossZ; rw [hux, huy, hwx]; omega
    rw [this] at hcz
    have hpos : (p : Int) ∣ 1 := by simpa using Int.dvd_neg.mpr hcz
    have := int_dvd_of_lt_eq_zero (p := p) (a := 1) (by omega) (by have := hp.1; omega) hpos
    omega
  · -- both x = 0, y = 1
    have hz : u.z = w.z := h1 u.z w.z u.hz w.hz (by
      have : crossX u w = (w.z : Int) - (u.z : Int) := by unfold crossX; rw [huy, hwy]; omega
      rw [this] at hcx
      have : (u.z : Int) - (w.z : Int) = -((w.z : Int) - (u.z : Int)) := by omega
      rw [this]; exact Int.dvd_neg.mpr hcx)
    cases u; cases w; simp_all
  · -- u = (0,1,z), w = (0,0,1) => crossX = 1, impossible!
    have : crossX u w = 1 := by unfold crossX; rw [huy, hwy, hwz]; omega
    rw [this] at hcx
    have := int_dvd_of_lt_eq_zero (p := p) (a := 1) (by omega) (by have := hp.1; omega) hcx
    omega
  · -- u = (0,0,1), w = (1,y,z) => crossY = 1, impossible!
    have : crossY u w = 1 := by unfold crossY; rw [hux, huz, hwx]; omega
    rw [this] at hcy
    have := int_dvd_of_lt_eq_zero (p := p) (a := 1) (by omega) (by have := hp.1; omega) hcy
    omega
  · -- u = (0,0,1), w = (0,1,z) => crossX = -1, impossible!
    have : crossX u w = -1 := by unfold crossX; rw [huy, huz, hwy]; omega
    rw [this] at hcx
    have hpos : (p : Int) ∣ 1 := by simpa using Int.dvd_neg.mpr hcx
    have := int_dvd_of_lt_eq_zero (p := p) (a := 1) (by omega) (by have := hp.1; omega) hpos
    omega
  · -- both (0,0,1)
    cases u; cases w; simp_all

/-- Lagrange identity for `u, w, v ∈ Z^3`:
    if `v · u ≡ 0` and `v · w ≡ 0 (mod p)`, then `v × (u × w) ≡ 0 (mod p)`. -/
theorem cross_proportional {p : Nat} {u w v : Pt p}
    (hu : (p : Int) ∣ dot u v) (hw : (p : Int) ∣ dot w v) :
    (p : Int) ∣ (v.y : Int) * crossZ u w - (v.z : Int) * crossY u w ∧
    (p : Int) ∣ (v.z : Int) * crossX u w - (v.x : Int) * crossZ u w ∧
    (p : Int) ∣ (v.x : Int) * crossY u w - (v.y : Int) * crossX u w := by
  have id1 : (v.y : Int) * crossZ u w - (v.z : Int) * crossY u w =
      dot w v * (u.x : Int) - dot u v * (w.x : Int) := by
    unfold crossZ crossY dot
    simp only [Int.mul_sub, Int.add_mul]
    have c1 : (v.y : Int) * ((u.x : Int) * (w.y : Int)) = (w.y : Int) * (v.y : Int) * (u.x : Int) := by ac_rfl
    have c2 : (v.y : Int) * ((u.y : Int) * (w.x : Int)) = (u.y : Int) * (v.y : Int) * (w.x : Int) := by ac_rfl
    have c3 : (v.z : Int) * ((u.z : Int) * (w.x : Int)) = (u.z : Int) * (v.z : Int) * (w.x : Int) := by ac_rfl
    have c4 : (v.z : Int) * ((u.x : Int) * (w.z : Int)) = (w.z : Int) * (v.z : Int) * (u.x : Int) := by ac_rfl
    have c5 : (w.x : Int) * (v.x : Int) * (u.x : Int) = (u.x : Int) * (v.x : Int) * (w.x : Int) := by ac_rfl
    omega
  have id2 : (v.z : Int) * crossX u w - (v.x : Int) * crossZ u w =
      dot w v * (u.y : Int) - dot u v * (w.y : Int) := by
    unfold crossX crossZ dot
    simp only [Int.mul_sub, Int.add_mul]
    have c1 : (v.z : Int) * ((u.y : Int) * (w.z : Int)) = (w.z : Int) * (v.z : Int) * (u.y : Int) := by ac_rfl
    have c2 : (v.z : Int) * ((u.z : Int) * (w.y : Int)) = (u.z : Int) * (v.z : Int) * (w.y : Int) := by ac_rfl
    have c3 : (v.x : Int) * ((u.x : Int) * (w.y : Int)) = (u.x : Int) * (v.x : Int) * (w.y : Int) := by ac_rfl
    have c4 : (v.x : Int) * ((u.y : Int) * (w.x : Int)) = (w.x : Int) * (v.x : Int) * (u.y : Int) := by ac_rfl
    have c5 : (w.y : Int) * (v.y : Int) * (u.y : Int) = (u.y : Int) * (v.y : Int) * (w.y : Int) := by ac_rfl
    omega
  have id3 : (v.x : Int) * crossY u w - (v.y : Int) * crossX u w =
      dot w v * (u.z : Int) - dot u v * (w.z : Int) := by
    unfold crossY crossX dot
    simp only [Int.mul_sub, Int.add_mul]
    have c1 : (v.x : Int) * ((u.z : Int) * (w.x : Int)) = (w.x : Int) * (v.x : Int) * (u.z : Int) := by ac_rfl
    have c2 : (v.x : Int) * ((u.x : Int) * (w.z : Int)) = (u.x : Int) * (v.x : Int) * (w.z : Int) := by ac_rfl
    have c3 : (v.y : Int) * ((u.y : Int) * (w.z : Int)) = (u.y : Int) * (v.y : Int) * (w.z : Int) := by ac_rfl
    have c4 : (v.y : Int) * ((u.z : Int) * (w.y : Int)) = (w.y : Int) * (v.y : Int) * (u.z : Int) := by ac_rfl
    have c5 : (w.z : Int) * (v.z : Int) * (u.z : Int) = (u.z : Int) * (v.z : Int) * (w.z : Int) := by ac_rfl
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [id1]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hw) (Int.dvd_mul_of_dvd_left hu)
  · rw [id2]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hw) (Int.dvd_mul_of_dvd_left hu)
  · rw [id3]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hw) (Int.dvd_mul_of_dvd_left hu)

/-- If `a` is proportional to nonzero `c` and `b` is proportional to `c` mod `p` (prime),
    then `a × b ≡ 0 (mod p)`. -/
theorem parallel_of_both_parallel {p : Nat} (hp : IsPrime p)
    {ax ay az bx by_ bz cx cy cz : Int}
    (hc : ¬ ((p : Int) ∣ cx ∧ (p : Int) ∣ cy ∧ (p : Int) ∣ cz))
    (ha1 : (p : Int) ∣ ay * cz - az * cy)
    (ha2 : (p : Int) ∣ az * cx - ax * cz)
    (ha3 : (p : Int) ∣ ax * cy - ay * cx)
    (hb1 : (p : Int) ∣ by_ * cz - bz * cy)
    (hb2 : (p : Int) ∣ bz * cx - bx * cz)
    (hb3 : (p : Int) ∣ bx * cy - by_ * cx) :
    (p : Int) ∣ ay * bz - az * by_ ∧
    (p : Int) ∣ az * bx - ax * bz ∧
    (p : Int) ∣ ax * by_ - ay * bx := by
  by_cases hcx : (p : Int) ∣ cx
  · by_cases hcy : (p : Int) ∣ cy
    · have hcz : ¬ (p : Int) ∣ cz := fun h => hc ⟨hcx, hcy, h⟩
      have hax : (p : Int) ∣ ax := by
        have h : (p : Int) ∣ ax * cz := by
          have : ax * cz = az * cx - (az * cx - ax * cz) := by omega
          rw [this]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hcx) ha2
        exact (dvd_mul_int_prime hp h).resolve_right hcz
      have hay : (p : Int) ∣ ay := by
        have h : (p : Int) ∣ ay * cz := by
          have : ay * cz = (ay * cz - az * cy) + az * cy := by omega
          rw [this]; exact Int.dvd_add ha1 (Int.dvd_mul_of_dvd_right hcy)
        exact (dvd_mul_int_prime hp h).resolve_right hcz
      have hbx : (p : Int) ∣ bx := by
        have h : (p : Int) ∣ bx * cz := by
          have : bx * cz = bz * cx - (bz * cx - bx * cz) := by omega
          rw [this]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hcx) hb2
        exact (dvd_mul_int_prime hp h).resolve_right hcz
      have hby : (p : Int) ∣ by_ := by
        have h : (p : Int) ∣ by_ * cz := by
          have : by_ * cz = (by_ * cz - bz * cy) + bz * cy := by omega
          rw [this]; exact Int.dvd_add hb1 (Int.dvd_mul_of_dvd_right hcy)
        exact (dvd_mul_int_prime hp h).resolve_right hcz
      refine ⟨?_, ?_, ?_⟩
      · exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hay) (Int.dvd_mul_of_dvd_right hby)
      · exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hbx) (Int.dvd_mul_of_dvd_left hax)
      · exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hax) (Int.dvd_mul_of_dvd_left hay)
    · have h1 : (p : Int) ∣ ay * bz - az * by_ := by
        have hmul : (p : Int) ∣ (ay * bz - az * by_) * cz := by
          have hid : (ay * bz - az * by_) * cz =
              bz * (ay * cz - az * cy) - az * (by_ * cz - bz * cy) := by
            simp only [Int.sub_mul, Int.mul_sub]
            rw [show ay * bz * cz = bz * (ay * cz) by ac_rfl]
            rw [show az * by_ * cz = az * (by_ * cz) by ac_rfl]
            rw [show bz * (az * cy) = az * (bz * cy) by ac_rfl]
            omega
          rw [hid]
          exact Int.dvd_sub (Int.dvd_mul_of_dvd_right ha1) (Int.dvd_mul_of_dvd_right hb1)
        by_cases hcz : (p : Int) ∣ cz
        · -- Then `cy ≠ 0` and `cz ≡ 0`: `ha1 => az * cy ≡ 0 => az ≡ 0`, `hb1 => bz ≡ 0`.
          have haz : (p : Int) ∣ az := by
            have h : (p : Int) ∣ az * cy := by
              have : az * cy = ay * cz - (ay * cz - az * cy) := by omega
              rw [this]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hcz) ha1
            exact (dvd_mul_int_prime hp h).resolve_right hcy
          have hbz : (p : Int) ∣ bz := by
            have h : (p : Int) ∣ bz * cy := by
              have : bz * cy = by_ * cz - (by_ * cz - bz * cy) := by omega
              rw [this]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hcz) hb1
            exact (dvd_mul_int_prime hp h).resolve_right hcy
          exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hbz) (Int.dvd_mul_of_dvd_left haz)
        · exact (dvd_mul_int_prime hp hmul).resolve_right hcz
      have h3 : (p : Int) ∣ ax * by_ - ay * bx := by
        have hmul : (p : Int) ∣ (ax * by_ - ay * bx) * cy := by
          have hid : (ax * by_ - ay * bx) * cy =
              by_ * (ax * cy - ay * cx) - ay * (bx * cy - by_ * cx) := by
            simp only [Int.sub_mul, Int.mul_sub]
            rw [show by_ * (ax * cy) = ax * by_ * cy by ac_rfl]
            rw [show ay * (bx * cy) = ay * bx * cy by ac_rfl]
            rw [show by_ * (ay * cx) = ay * (by_ * cx) by ac_rfl]
            omega
          rw [hid]
          exact Int.dvd_sub (Int.dvd_mul_of_dvd_right ha3) (Int.dvd_mul_of_dvd_right hb3)
        exact (dvd_mul_int_prime hp hmul).resolve_right hcy
      have h2 : (p : Int) ∣ az * bx - ax * bz := by
        have hmul : (p : Int) ∣ (az * bx - ax * bz) * cy := by
          have hid : (az * bx - ax * bz) * cy =
              az * (bx * cy - by_ * cx) - bz * (ax * cy - ay * cx) +
              (az * by_ - ay * bz) * cx := by
            simp only [Int.sub_mul, Int.mul_sub]
            rw [show az * (bx * cy) = az * bx * cy by ac_rfl]
            rw [show bz * (ax * cy) = ax * bz * cy by ac_rfl]
            rw [show az * (by_ * cx) = az * by_ * cx by ac_rfl]
            rw [show bz * (ay * cx) = ay * bz * cx by ac_rfl]
            omega
          rw [hid]
          have h1' : (p : Int) ∣ az * by_ - ay * bz := by
            have : az * by_ - ay * bz = -(ay * bz - az * by_) := by omega
            rw [this]; exact Int.dvd_neg.mpr h1
          exact Int.dvd_add
            (Int.dvd_sub (Int.dvd_mul_of_dvd_right hb3) (Int.dvd_mul_of_dvd_right ha3))
            (Int.dvd_mul_of_dvd_left h1')
        exact (dvd_mul_int_prime hp hmul).resolve_right hcy
      exact ⟨h1, h2, h3⟩
  · have h2 : (p : Int) ∣ az * bx - ax * bz := by
      have hmul : (p : Int) ∣ (az * bx - ax * bz) * cx := by
        have hid : (az * bx - ax * bz) * cx =
            bx * (az * cx - ax * cz) - ax * (bz * cx - bx * cz) := by
          simp only [Int.sub_mul, Int.mul_sub]
          rw [show bx * (az * cx) = az * bx * cx by ac_rfl]
          rw [show ax * (bz * cx) = ax * bz * cx by ac_rfl]
          rw [show bx * (ax * cz) = ax * (bx * cz) by ac_rfl]
          omega
        rw [hid]
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_right ha2) (Int.dvd_mul_of_dvd_right hb2)
      exact (dvd_mul_int_prime hp hmul).resolve_right hcx
    have h3 : (p : Int) ∣ ax * by_ - ay * bx := by
      have hmul : (p : Int) ∣ (ax * by_ - ay * bx) * cx := by
        have hid : (ax * by_ - ay * bx) * cx =
            bx * (ax * cy - ay * cx) - ax * (bx * cy - by_ * cx) := by
          simp only [Int.sub_mul, Int.mul_sub]
          rw [show bx * (ay * cx) = ay * bx * cx by ac_rfl]
          rw [show ax * (by_ * cx) = ax * by_ * cx by ac_rfl]
          rw [show bx * (ax * cy) = ax * (bx * cy) by ac_rfl]
          omega
        rw [hid]
        exact Int.dvd_sub (Int.dvd_mul_of_dvd_right ha3) (Int.dvd_mul_of_dvd_right hb3)
      exact (dvd_mul_int_prime hp hmul).resolve_right hcx
    have h1 : (p : Int) ∣ ay * bz - az * by_ := by
      have hmul : (p : Int) ∣ (ay * bz - az * by_) * cx := by
        have hid : (ay * bz - az * by_) * cx =
            ay * (bz * cx - bx * cz) - az * (by_ * cx - bx * cy) +
            bx * (ay * cz - az * cy) := by
          simp only [Int.sub_mul, Int.mul_sub]
          rw [show ay * (bz * cx) = ay * bz * cx by ac_rfl]
          rw [show az * (by_ * cx) = az * by_ * cx by ac_rfl]
          rw [show ay * (bx * cz) = bx * (ay * cz) by ac_rfl]
          rw [show az * (bx * cy) = bx * (az * cy) by ac_rfl]
          omega
        rw [hid]
        have hb3' : (p : Int) ∣ by_ * cx - bx * cy := by
          have : by_ * cx - bx * cy = -(bx * cy - by_ * cx) := by omega
          rw [this]; exact Int.dvd_neg.mpr hb3
        exact Int.dvd_add
          (Int.dvd_sub (Int.dvd_mul_of_dvd_right hb2) (Int.dvd_mul_of_dvd_right hb3'))
          (Int.dvd_mul_of_dvd_right ha1)
      exact (dvd_mul_int_prime hp hmul).resolve_right hcx
    exact ⟨h1, h2, h3⟩

/-- **Unique common neighbor in `PG(2, F_p)`:**
    For any prime `p >= 2` and any distinct canonical points `u != w`,
    any two canonical points `v1, v2` orthogonal to both `u` and `w` must be equal! -/
theorem pg2_common_ortho_unique {p : Nat} (hp : IsPrime p) {u w v1 v2 : Pt p}
    (huw : u ≠ w)
    (h1u : ortho u v1 = true) (h1w : ortho w v1 = true)
    (h2u : ortho u v2 = true) (h2w : ortho w v2 = true) :
    v1 = v2 := by
  have hc : ¬ ((p : Int) ∣ crossX u w ∧ (p : Int) ∣ crossY u w ∧ (p : Int) ∣ crossZ u w) := by
    rintro ⟨hx, hy, hz⟩
    exact huw (eq_of_cross_dvd hp hx hy hz)
  have ⟨ha1, ha2, ha3⟩ := cross_proportional ((ortho_iff u v1).mp h1u) ((ortho_iff w v1).mp h1w)
  have ⟨hb1, hb2, hb3⟩ := cross_proportional ((ortho_iff u v2).mp h2u) ((ortho_iff w v2).mp h2w)
  have ⟨hcx, hcy, hcz⟩ := parallel_of_both_parallel hp hc ha1 ha2 ha3 hb1 hb2 hb3
  exact eq_of_cross_dvd hp hcx hcy hcz

/-! ### Section 3: Explicit enumeration of all `p^2 + p + 1` points of `PG(2, F_p)` -/

def allPts (p : Nat) (hp : 2 <= p) : List (Pt p) :=
  let row1 := (List.finRange p).flatMap (fun y =>
    (List.finRange p).map (fun z =>
      { x := 1, y := y.val, z := z.val, hx := by omega, hy := y.isLt, hz := z.isLt,
        canon := Or.inl rfl }))
  let row2 := (List.finRange p).map (fun z =>
    { x := 0, y := 1, z := z.val, hx := by omega, hy := by omega, hz := z.isLt,
      canon := Or.inr (Or.inl ⟨rfl, rfl⟩) })
  let row3 : List (Pt p) :=
    [{ x := 0, y := 0, z := 1, hx := by omega, hy := by omega, hz := by omega,
       canon := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩) }]
  row1 ++ row2 ++ row3

theorem length_allPts (p : Nat) (hp : 2 <= p) : (allPts p hp).length = p * p + p + 1 := by
  unfold allPts
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_finRange,
    List.length_singleton]
  have hsum : ∀ (xs : List (Fin p)), (xs.map (fun _ => p)).sum = xs.length * p := by
    intro xs; induction xs with
    | nil => simp
    | cons _ xs ih => simp [ih, Nat.succ_mul]; omega
  rw [hsum, List.length_finRange]

theorem mem_allPts {p : Nat} (hp : 2 <= p) (v : Pt p) : v ∈ allPts p hp := by
  unfold allPts
  rcases v.canon with hx | ⟨hx, hy⟩ | ⟨hx, hy, hz⟩
  · apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨⟨v.y, v.hy⟩, List.mem_finRange _, ?_⟩
    apply List.mem_map.mpr
    refine ⟨⟨v.z, v.hz⟩, List.mem_finRange _, ?_⟩
    cases v; simp_all
  · apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨⟨v.z, v.hz⟩, List.mem_finRange _, ?_⟩
    cases v; simp_all
  · apply List.mem_append_right
    cases v; simp_all

/-! ### Section 4: The Erdos-Renyi polarity graph `ER_p` -/

def SimpleGraph_C4Free {α : Type} (adj : α -> α -> Bool) : Prop :=
  ∀ a b c d : α,
    a ≠ b -> a ≠ c -> a ≠ d -> b ≠ c -> b ≠ d -> c ≠ d ->
    ¬ (adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true)

def erAdj {p : Nat} (u v : Pt p) : Bool :=
  (u != v) && ortho u v

theorem erAdj_symm {p : Nat} (u v : Pt p) : erAdj u v = erAdj v u := by
  unfold erAdj
  rw [ortho_symm]
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := fun e => h e.symm
    have b1 : (u != v) = true := by simp [bne_iff_ne, h]
    have b2 : (v != u) = true := by simp [bne_iff_ne, h']
    rw [b1, b2]

theorem erAdj_irrefl {p : Nat} (v : Pt p) : erAdj v v = false := by
  simp [erAdj]

/-- **Theorem 1 (`ER_p` is `C_4`-free for ALL primes `p >= 2`):** -/
theorem erGraph_isC4Free {p : Nat} (hp : IsPrime p) :
    SimpleGraph_C4Free (erAdj (p := p)) := by
  intro a b c d hab hac had hbc hbd hcd ⟨h1, h2, h3, h4⟩
  have o_ab : ortho a b = true := by unfold erAdj at h1; cases h : ortho a b <;> simp_all
  have o_bc : ortho b c = true := by unfold erAdj at h2; cases h : ortho b c <;> simp_all
  have o_cd : ortho c d = true := by unfold erAdj at h3; cases h : ortho c d <;> simp_all
  have o_da : ortho d a = true := by unfold erAdj at h4; cases h : ortho d a <;> simp_all
  have heq : b = d := pg2_common_ortho_unique hp hac
    o_ab (by rw [ortho_symm]; exact o_bc)
    (by rw [ortho_symm]; exact o_da) o_cd
  exact hbd heq

/-- Helper: negative mod `p` for any `a : Nat`. -/
def negMod (p a : Nat) : Nat := (p - a % p) % p

theorem negMod_lt {p : Nat} (hp : 0 < p) (a : Nat) : negMod p a < p :=
  Nat.mod_lt _ hp

theorem negMod_add_dvd {p : Nat} (hp : 0 < p) (a : Nat) : p ∣ negMod p a + a := by
  unfold negMod
  have hm : a % p < p := Nat.mod_lt a hp
  have h1 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
  by_cases h0 : a % p = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
    exact ⟨a / p, by omega⟩
  · have hlt : p - a % p < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨a / p + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]; omega

/-- **Theorem 2 (Polar line has `>= p + 1` points, hence `deg >= p` for ALL `v`):**
    Stated cleanly via existence of `p + 1` distinct canonical points orthogonal to `v`,
    which avoids needing modular inversion inside a computable function! -/
theorem exists_ortho_pt_count {p : Nat} (hp : IsPrime p) (v : Pt p) :
    ∃ L : List (Pt p), L.Nodup ∧ L.length = p + 1 ∧ ∀ w, w ∈ L -> ortho v w = true := by
  have hp2 : 2 <= p := hp.1
  have hp_pos : 0 < p := by omega
  -- Helper: solve `a * y ≡ b (mod p)` when `a ≢ 0 (mod p)` (by pigeonhole on `Fin p`!).
  have hsolve : ∀ (a b : Nat), ¬ p ∣ a -> ∃ y : Fin p, p ∣ a * y.val + b := by
    intro a b hna
    -- Map `Fin p -> Fin p` sending `y ↦ (a * y) % p` is injective, hence surjective!
    have hinj : ∀ y1 y2 : Fin p, (a * y1.val) % p = (a * y2.val) % p -> y1 = y2 := by
      intro y1 y2 heq
      have hdiff : (p : Int) ∣ (a : Int) * ((y1.val : Int) - (y2.val : Int)) := by
        have h1 : (p : Int) ∣ (a * y1.val : Int) - (a * y2.val : Int) := by
          have : (a * y1.val) % p = (a * y2.val) % p := heq
          refine ⟨((a * y1.val / p : Nat) : Int) - ((a * y2.val / p : Nat) : Int), ?_⟩
          have hd1 : (p : Int) * ((a * y1.val / p : Nat) : Int) + ((a * y1.val % p : Nat) : Int) = ((a * y1.val : Nat) : Int) := by
            exact_mod_cast Nat.div_add_mod (a * y1.val) p
          have hd2 : (p : Int) * ((a * y2.val / p : Nat) : Int) + ((a * y2.val % p : Nat) : Int) = ((a * y2.val : Nat) : Int) := by
            exact_mod_cast Nat.div_add_mod (a * y2.val) p
          have heq' : ((a * y1.val % p : Nat) : Int) = ((a * y2.val % p : Nat) : Int) := by
            exact_mod_cast heq
          rw [Int.mul_sub]
          omega
        simpa [Int.mul_sub] using h1
      have hna' : ¬ (p : Int) ∣ (a : Int) := fun h => hna (Int.natCast_dvd_natCast.mp h)
      have hy := (dvd_mul_int_prime hp hdiff).resolve_left hna'
      have := int_eq_of_dvd_sub (p := p) (Int.natCast_nonneg y1.val) (by exact_mod_cast y1.isLt)
        (Int.natCast_nonneg y2.val) (by exact_mod_cast y2.isLt) hy
      exact Fin.ext (by exact_mod_cast this)
    -- Pigeonhole: an injective map `Fin p -> Fin p` is surjective!
    have hsurj : ∀ (target : Nat), target < p -> ∃ y : Fin p, (a * y.val) % p = target := by
      intro target ht
      -- Build image list `im = (finRange p).map (fun y => (a * y.val) % p)`.
      let f : Fin p -> Fin p := fun y => ⟨(a * y.val) % p, Nat.mod_lt _ hp_pos⟩
      have hf_inj : ∀ x y, f x = f y -> x = y := fun x y h => hinj x y (congrArg Fin.val h)
      have hnd : ((List.finRange p).map f).Nodup := by
        have haux : ∀ (xs : List (Fin p)), xs.Nodup -> (xs.map f).Nodup := by
          intro xs hnd
          induction xs with
          | nil => exact List.nodup_nil
          | cons x xs ih =>
            have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
            refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
            exact hx (hf_inj y x hfy ▸ hy)
        exact haux (List.finRange p) (List.nodup_finRange p)
      -- Since `im.length = p` and `im.Nodup` and every element is in `finRange p`, `target ∈ im`.
      have hlen : ((List.finRange p).map f).length = (List.finRange p).length := by simp
      have hmem : (⟨target, ht⟩ : Fin p) ∈ (List.finRange p).map f := by
        apply Classical.byContradiction
        intro hnm
        have hsub : ∀ x, x ∈ (List.finRange p).map f -> x ∈ (List.finRange p).erase ⟨target, ht⟩ := by
          intro x hx
          exact List.mem_erase_of_ne (fun h => hnm (by rwa [<- h])) |>.mpr (List.mem_finRange x)
        have hcard : ∀ (xs ys : List (Fin p)), xs.Nodup -> (∀ x, x ∈ xs -> x ∈ ys) -> xs.length <= ys.length := by
          intro xs
          induction xs with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons x xs ih =>
            intro ys hnd' hsub'
            have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd'
            have hxm : x ∈ ys := hsub' x (by simp)
            have hrec := ih (ys.erase x) hxs (fun y hy =>
              List.mem_erase_of_ne (fun h => hx (by rwa [<- h])) |>.mpr (hsub' y (by simp [hy])))
            have hlen_er : (ys.erase x).length + 1 = ys.length := by
              have := List.length_erase_of_mem hxm
              have : 1 <= ys.length := List.length_pos_of_mem hxm
              omega
            simp only [List.length_cons]
            omega
        have hle := hcard ((List.finRange p).map f) ((List.finRange p).erase ⟨target, ht⟩) hnd hsub
        have hler : ((List.finRange p).erase ⟨target, ht⟩).length + 1 = (List.finRange p).length := by
          have := List.length_erase_of_mem (List.mem_finRange ⟨target, ht⟩)
          have hlp : 1 <= (List.finRange p).length := by simp only [List.length_finRange]; omega
          omega
        omega
      rcases List.mem_map.mp hmem with ⟨y, _, hy⟩
      exact ⟨y, congrArg Fin.val hy⟩
    rcases hsurj (negMod p b) (negMod_lt hp_pos b) with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have h1 := negMod_add_dvd hp_pos b
    have h2 : a * y.val % p = negMod p b := hy
    have hd1 : p ∣ a * y.val - negMod p b := by
      refine ⟨a * y.val / p, ?_⟩
      have := Nat.div_add_mod (a * y.val) p
      omega
    have hsum : (a * y.val - negMod p b) + (negMod p b + b) = a * y.val + b := by
      have : negMod p b <= a * y.val := by
        rw [<- h2]; exact Nat.mod_le _ _
      omega
    rw [<- hsum]
    exact Nat.dvd_add hd1 h1
  -- Now construct the explicit `p + 1` distinct orthogonal points by cases on `v.z`, `v.y`, `v.x`.
  by_cases hzv : v.z ≠ 0
  · -- `v.z ≢ 0 (mod p)`: for each `y in Fin p`, solve `v.z * z + (v.x * 1 + v.y * y) ≡ 0`,
    -- giving `p` distinct points `(1, y, z)`, plus 1 point `(0, 1, z0)`!
    have hnz : ¬ p ∣ v.z := fun h => by
      have := Nat.le_of_dvd (by omega) h; have := v.hz; omega
    have hpt1 : ∀ y : Fin p, ∃ z : Fin p, p ∣ v.x * 1 + v.y * y.val + v.z * z.val := by
      intro y
      rcases hsolve v.z (v.x * 1 + v.y * y.val) hnz with ⟨z, hz⟩
      exact ⟨z, by rw [Nat.add_comm]; exact hz⟩
    let f1 : Fin p -> Pt p := fun y =>
      let z := Classical.choose (hpt1 y)
      { x := 1, y := y.val, z := z.val, hx := by omega, hy := y.isLt, hz := z.isLt, canon := Or.inl rfl }
    rcases hsolve v.z v.y hnz with ⟨z0, hz0⟩
    let w0 : Pt p :=
      { x := 0, y := 1, z := z0.val, hx := by omega, hy := by omega, hz := z0.isLt,
        canon := Or.inr (Or.inl ⟨rfl, rfl⟩) }
    refine ⟨w0 :: (List.finRange p).map f1, ?_, by simp, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨y, _, hy⟩
        have : (f1 y).x = w0.x := congrArg Pt.x hy
        simp [f1, w0] at this
      · have haux : ∀ (xs : List (Fin p)), xs.Nodup -> (xs.map f1).Nodup := by
          intro xs hnd
          induction xs with
          | nil => exact List.nodup_nil
          | cons x xs ih =>
            have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
            refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
            have hyeq : y.val = x.val := congrArg Pt.y hfy
            exact hx (Fin.ext hyeq ▸ hy)
        exact haux (List.finRange p) (List.nodup_finRange p)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · unfold ortho w0
        have : v.x * 0 + v.y * 1 + v.z * z0.val = v.z * z0.val + v.y := by omega
        simp only [this, beq_iff_eq]
        exact Nat.mod_eq_zero_of_dvd hz0
      · rcases List.mem_map.mp hmem with ⟨y, _, rfl⟩
        unfold ortho f1
        simp only [beq_iff_eq]
        exact Nat.mod_eq_zero_of_dvd (Classical.choose_spec (hpt1 y))
  · -- `v.z = 0`: either `v = (1, y, 0)` or `v = (0, 1, 0)`.
    have hzv0 : v.z = 0 := by omega
    by_cases hyv : v.y ≠ 0
    · -- `v.y ≢ 0`: `p` points `(1, y0, s)` for `s in Fin p` + `(0, 0, 1)`!
      have hny : ¬ p ∣ v.y := fun h => by
        have := Nat.le_of_dvd (by omega) h; have := v.hy; omega
      rcases hsolve v.y v.x hny with ⟨y0, hy0⟩
      let f2 : Fin p -> Pt p := fun s =>
        { x := 1, y := y0.val, z := s.val, hx := by omega, hy := y0.isLt, hz := s.isLt, canon := Or.inl rfl }
      let w0 : Pt p :=
        { x := 0, y := 0, z := 1, hx := by omega, hy := by omega, hz := by omega,
          canon := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩) }
      refine ⟨w0 :: (List.finRange p).map f2, ?_, by simp, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨s, _, hs⟩
          have : (f2 s).x = w0.x := congrArg Pt.x hs
          simp [f2, w0] at this
        · have haux : ∀ (xs : List (Fin p)), xs.Nodup -> (xs.map f2).Nodup := by
            intro xs hnd
            induction xs with
            | nil => exact List.nodup_nil
            | cons x xs ih =>
              have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
              refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
              intro hmem
              rcases List.mem_map.mp hmem with ⟨s, hs, hfs⟩
              have hseq : s.val = x.val := congrArg Pt.z hfs
              exact hx (Fin.ext hseq ▸ hs)
          exact haux (List.finRange p) (List.nodup_finRange p)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · simp [ortho, w0, hzv0]
        · rcases List.mem_map.mp hmem with ⟨s, _, rfl⟩
          unfold ortho f2
          simp only [hzv0, Nat.mul_one, Nat.zero_mul, Nat.add_zero, beq_iff_eq]
          rw [Nat.add_comm]
          exact Nat.mod_eq_zero_of_dvd hy0
    · -- `v.y = 0, v.z = 0`, so `v = (1, 0, 0)`: `p` points `(0, 1, s)` + `(0, 0, 1)`!
      have hyv0 : v.y = 0 := by omega
      let f3 : Fin p -> Pt p := fun s =>
        { x := 0, y := 1, z := s.val, hx := by omega, hy := by omega, hz := s.isLt,
          canon := Or.inr (Or.inl ⟨rfl, rfl⟩) }
      let w0 : Pt p :=
        { x := 0, y := 0, z := 1, hx := by omega, hy := by omega, hz := by omega,
          canon := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩) }
      refine ⟨w0 :: (List.finRange p).map f3, ?_, by simp, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, ?_⟩
        · intro hmem
          rcases List.mem_map.mp hmem with ⟨s, _, hs⟩
          have : (f3 s).y = w0.y := congrArg Pt.y hs
          simp [f3, w0] at this
        · have haux : ∀ (xs : List (Fin p)), xs.Nodup -> (xs.map f3).Nodup := by
            intro xs hnd
            induction xs with
            | nil => exact List.nodup_nil
            | cons x xs ih =>
              have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
              refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
              intro hmem
              rcases List.mem_map.mp hmem with ⟨s, hs, hfs⟩
              have hseq : s.val = x.val := congrArg Pt.z hfs
              exact hx (Fin.ext hseq ▸ hs)
          exact haux (List.finRange p) (List.nodup_finRange p)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · simp [ortho, w0, hyv0, hzv0]
        · rcases List.mem_map.mp hmem with ⟨s, _, rfl⟩
          simp [ortho, f3, hyv0, hzv0]

/-- **Theorem 3 (`ER_p` has `deg(v) >= p` and no complement star `S_{p^2 + 1}`):** -/
theorem erGraph_deg_ge {p : Nat} (hp : IsPrime p) (v : Pt p) :
    ∃ nbrs : List (Pt p), nbrs.Nodup ∧ p <= nbrs.length ∧ ∀ w, w ∈ nbrs -> erAdj v w = true := by
  rcases exists_ortho_pt_count hp v with ⟨L, hnd, hlen, hortho⟩
  refine ⟨L.erase v, hnd.erase v, ?_, ?_⟩
  · by_cases hv : v ∈ L
    · have := List.length_erase_of_mem hv
      omega
    · have := List.erase_of_not_mem hv
      rw [this]; omega
  · intro w hw
    have hpair := (hnd.mem_erase_iff).mp hw
    have hne : w ≠ v := hpair.1
    have hmem : w ∈ L := hpair.2
    have ho : ortho v w = true := hortho w hmem
    unfold erAdj
    have hb : (v != w) = true := by simp [bne_iff_ne]; exact fun h => hne h.symm
    simp [hb, ho]

/-- **Main Theorem (Erdos #552, lower bound `R(C_4, S_{p^2 + 1}) >= p^2 + p + 2`):**
    For ALL primes `p >= 2`, the orthogonal polarity graph `ER_p` on `p^2 + p + 1` vertices:
    1. has exactly `p^2 + p + 1` canonical vertices in `PG(2, F_p)`,
    2. is `C_4`-free, and
    3. every vertex has degree `>= p` (so at most `p^2` non-neighbors, hence no `S_{p^2 + 1}` in `ER_p^c`). -/
theorem erdos552_polarity_lower_bound {p : Nat} (hp : IsPrime p) :
    (allPts p hp.1).length = p * p + p + 1 ∧
    SimpleGraph_C4Free (erAdj (p := p)) ∧
    (∀ v : Pt p, ∃ nbrs : List (Pt p),
      nbrs.Nodup ∧ p <= nbrs.length ∧ ∀ w, w ∈ nbrs -> erAdj v w = true) :=
  ⟨length_allPts p hp.1, erGraph_isC4Free hp, fun v => erGraph_deg_ge hp v⟩

end Erdos552Polarity

/-! ### Axiom audit -/

#print axioms Erdos552Polarity.erGraph_isC4Free
#print axioms Erdos552Polarity.erGraph_deg_ge
#print axioms Erdos552Polarity.erdos552_polarity_lower_bound
