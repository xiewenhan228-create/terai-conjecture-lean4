module

@[expose] public section

/-
  TeraiConjecture/Basic.lean
  Self-contained Gaussian integer ring `GInt` (`Z[i]`, `i^2 + 1 = 0`), centered
  Euclidean division, Bezout GCD, UFD coprime power splitting in `Z[i]` and `Nat`,
  primitive Pythagorean triple parameterization, and Mordell's sum-of-two-squares
  odd-power factorization theorem.
  100% core Lean 4 (`v4.37.1`, `Init` only), zero external dependencies, zero `sorry`.
-/

macro "by_contra " h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h => ?_))

namespace TeraiConjecture

/-! ### Elementary Integer Order and Power Helpers -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : (-x) * (-x) = x * x := by grind
    rw [← hm]; exact Int.mul_nonneg hn hn

theorem int_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h0 | h0 <;> exact h0

theorem int_sq_ge_of_ge {a x : Int} (ha : 0 ≤ a) (hx : a ≤ x) : a * a ≤ x * x :=
  Int.mul_le_mul hx hx ha (by omega)

theorem int_sq_ge_of_le_neg {a x : Int} (ha : 0 ≤ a) (hx : x ≤ -a) : a * a ≤ x * x := by
  have h1 : a ≤ -x := by omega
  have h2 : a * a ≤ (-x) * (-x) := Int.mul_le_mul h1 h1 ha (by omega)
  have hm : (-x) * (-x) = x * x := by grind
  rwa [hm] at h2

theorem int_sq_le_of_abs_le {x N : Int} (hN : 0 ≤ N) (hlo : -N ≤ x) (hhi : x ≤ N) :
    x * x ≤ N * N := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_le_mul hhi hhi hx hN
  · have hnx : 0 ≤ -x := by omega
    have hnhi : -x ≤ N := by omega
    have hmul : (-x) * (-x) ≤ N * N := Int.mul_le_mul hnhi hnhi hnx hN
    have hm : (-x) * (-x) = x * x := by grind
    rwa [hm] at hmul

theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos hx k) hx

theorem int_pow_ge_one {x : Int} (hx : 1 ≤ x) : ∀ k : Nat, 1 ≤ x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ]
    have ih := int_pow_ge_one hx k
    have := Int.mul_le_mul ih hx (by decide) (by omega)
    omega

theorem int_pow_ge_of_ge {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Int.pow_succ, Int.pow_succ]
    have hpow_nn : 0 ≤ a ^ k := by
      induction k with
      | zero => simp
      | succ m ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih ha
    exact Int.mul_le_mul (int_pow_ge_of_ge ha hab k) hab ha (by
      have := int_pow_ge_of_ge ha hab k; omega)

theorem int_pow_strict_mono_base {a b : Int} {k : Nat} (hk : 1 ≤ k) (ha : 0 ≤ a) (hab : a < b) :
    a ^ k < b ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero =>
      have h1 : ∀ x : Int, x ^ (1 : Nat) = x := fun x => by simp [Int.pow_succ]
      rw [h1, h1]; exact hab
    | succ r ih =>
      have ih' := ih (by omega)
      rw [Int.pow_succ a (r + 1), Int.pow_succ b (r + 1)]
      have ha_pow_nn : 0 ≤ a ^ (r + 1) := by
        have h1 : (0 : Int) ^ (r + 1) ≤ a ^ (r + 1) := int_pow_ge_of_ge (by decide) ha (r + 1)
        have h0 : (0 : Int) ^ (r + 1) = 0 := by simp [Int.pow_succ]
        omega
      have hb_pos : 0 < b := by omega
      have hlt1 : a ^ (r + 1) * a ≤ a ^ (r + 1) * b :=
        Int.mul_le_mul_of_nonneg_left (by omega) ha_pow_nn
      have hlt2 : a ^ (r + 1) * b < b ^ (r + 1) * b :=
        Int.mul_lt_mul_of_pos_right ih' hb_pos
      omega

theorem int_pow_inj_nonneg {a b : Int} {k : Nat} (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (heq : a ^ k = b ^ k) : a = b := by
  by_contra hne
  rcases Int.lt_trichotomy a b with hlt | heq' | hgt
  · have := int_pow_strict_mono_base hk ha hlt; omega
  · exact hne heq'
  · have := int_pow_strict_mono_base hk hb hgt; omega

/-- A Gaussian integer `re + im * i`, where `i² = -1`. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def ofInt (n : Int) : GInt := ⟨n, 0⟩

instance : OfNat GInt n := ⟨⟨Int.ofNat n, 0⟩⟩

def zero : GInt := ⟨0, 0⟩
def one  : GInt := ⟨1, 0⟩
/-- The imaginary unit `i`, satisfying `i² = -1`. -/
def iu   : GInt := ⟨0, 1⟩
/-- The ramified prime `π₂ = 1 + i` above `2`, satisfying `2 = -i · π₂²` and `N(π₂) = 2`. -/
def pi2  : GInt := ⟨1, 1⟩

def add (x y : GInt) : GInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : GInt) : GInt := ⟨-x.re, -x.im⟩
def sub (x y : GInt) : GInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : GInt) : GInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- Complex conjugation `conj(a + bi) = a - bi`. -/
def conj (x : GInt) : GInt := ⟨x.re, -x.im⟩

/-- Algebraic norm `N(a + bi) = a² + b²`. -/
def norm (x : GInt) : Int := x.re * x.re + x.im * x.im

def gpow (x : GInt) : Nat → GInt
  | 0 => 1
  | k + 1 => mul (gpow x k) x

instance : Add GInt := ⟨add⟩
instance : Neg GInt := ⟨neg⟩
instance : Sub GInt := ⟨sub⟩
instance : Mul GInt := ⟨mul⟩
instance : Pow GInt Nat := ⟨gpow⟩

@[ext]
theorem ext {x y : GInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : GInt).re = Int.ofNat n := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : GInt).im = 0 := rfl
@[simp] theorem zero_re : (0 : GInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GInt).im = 0 := rfl
@[simp] theorem one_re  : (1 : GInt).re = 1 := rfl
@[simp] theorem one_im  : (1 : GInt).im = 0 := rfl
@[simp] theorem ofInt_re (n : Int) : (ofInt n).re = n := rfl
@[simp] theorem ofInt_im (n : Int) : (ofInt n).im = 0 := rfl
@[simp] theorem add_re (x y : GInt) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : GInt) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : GInt) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : GInt) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : GInt) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : GInt) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : GInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : GInt) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem conj_re (x : GInt) : (conj x).re = x.re := rfl
@[simp] theorem conj_im (x : GInt) : (conj x).im = -x.im := rfl

@[simp] theorem pow_zero (x : GInt) : x ^ (0 : Nat) = 1 := rfl
@[simp] theorem pow_succ (x : GInt) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl

theorem one_mul (x : GInt) : 1 * x = x := by apply ext <;> simp
theorem mul_one (x : GInt) : x * 1 = x := by apply ext <;> simp
theorem zero_mul (x : GInt) : 0 * x = 0 := by apply ext <;> simp
theorem mul_zero (x : GInt) : x * 0 = 0 := by apply ext <;> simp

theorem pow_one (x : GInt) : x ^ (1 : Nat) = x := one_mul x
theorem pow_two (x : GInt) : x ^ (2 : Nat) = x * x := by
  change ((1 : GInt) * x) * x = x * x; rw [one_mul]
theorem pow_three (x : GInt) : x ^ (3 : Nat) = x * x * x := by
  change (((1 : GInt) * x) * x) * x = x * x * x; rw [one_mul]
theorem pow_four (x : GInt) : x ^ (4 : Nat) = x * x * x * x := by
  change ((((1 : GInt) * x) * x) * x) * x = x * x * x * x; rw [one_mul]

/-! ### Commutative Ring Identities -/

theorem add_comm (x y : GInt) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc (x y z : GInt) : x + y + z = x + (y + z) := by apply ext <;> simp <;> omega
theorem zero_add (x : GInt) : 0 + x = x := by apply ext <;> simp
theorem add_zero (x : GInt) : x + 0 = x := by apply ext <;> simp
theorem add_neg_cancel (x : GInt) : x + (-x) = 0 := by apply ext <;> simp <;> omega
theorem neg_add_cancel (x : GInt) : (-x) + x = 0 := by apply ext <;> simp <;> omega
theorem sub_eq_add_neg (x y : GInt) : x - y = x + (-y) := by apply ext <;> simp <;> omega
theorem sub_self (x : GInt) : x - x = 0 := by apply ext <;> simp

theorem mul_comm (x y : GInt) : x * y = y * x := by apply ext <;> simp <;> grind
theorem mul_assoc (x y z : GInt) : x * y * z = x * (y * z) := by apply ext <;> simp <;> grind
theorem left_distrib (x y z : GInt) : x * (y + z) = x * y + x * z := by apply ext <;> simp <;> grind
theorem right_distrib (x y z : GInt) : (x + y) * z = x * z + y * z := by apply ext <;> simp <;> grind
theorem mul_sub (x y z : GInt) : x * (y - z) = x * y - x * z := by apply ext <;> simp <;> grind
theorem sub_mul (x y z : GInt) : (x - y) * z = x * z - y * z := by apply ext <;> simp <;> grind
theorem neg_mul (x y : GInt) : (-x) * y = -(x * y) := by apply ext <;> simp <;> grind
theorem mul_neg (x y : GInt) : x * (-y) = -(x * y) := by apply ext <;> simp <;> grind
theorem neg_neg (x : GInt) : -(-x) = x := by apply ext <;> simp

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by apply ext <;> simp
theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by apply ext <;> simp
theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by apply ext <;> simp
theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by apply ext <;> simp
theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := congrArg GInt.re h

theorem ofInt_pow (a : Int) : ∀ k : Nat, ofInt (a ^ k) = (ofInt a) ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by rw [Int.pow_succ, ofInt_mul, ofInt_pow a k, pow_succ]

theorem mul_pow (x y : GInt) : ∀ k : Nat, (x * y) ^ k = x ^ k * y ^ k
  | 0 => by apply ext <;> simp
  | k + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow x y k]
    apply ext <;> simp <;> grind

theorem pow_add (x : GInt) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp [mul_one]
  | n + 1 => by rw [Nat.add_succ, pow_succ, pow_succ, pow_add x m n, mul_assoc]

theorem pow_mul (x : GInt) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, pow_add, pow_succ, pow_mul x m n]

/-! ### Conjugation and Norm -/

theorem conj_add (x y : GInt) : conj (x + y) = conj x + conj y := by apply ext <;> simp <;> omega
theorem conj_sub (x y : GInt) : conj (x - y) = conj x - conj y := by apply ext <;> simp <;> omega
theorem conj_neg (x : GInt) : conj (-x) = -conj x := by apply ext <;> simp <;> omega
theorem conj_mul (x y : GInt) : conj (x * y) = conj x * conj y := by apply ext <;> simp <;> grind
theorem conj_conj (x : GInt) : conj (conj x) = x := by apply ext <;> simp
theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by apply ext <;> simp

theorem conj_pow (x : GInt) : ∀ k : Nat, conj (x ^ k) = (conj x) ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, conj_mul, conj_pow x k, pow_succ]

theorem mul_conj (x : GInt) : x * conj x = ofInt (norm x) := by
  apply ext <;> simp [norm] <;> grind

theorem conj_mul_self (x : GInt) : conj x * x = ofInt (norm x) := by
  rw [mul_comm, mul_conj]

theorem norm_nonneg (x : GInt) : 0 ≤ norm x := by
  unfold norm
  have h1 := int_sq_nonneg x.re
  have h2 := int_sq_nonneg x.im
  omega

theorem norm_eq_zero_iff (x : GInt) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold norm at h
    have h1 := int_sq_nonneg x.re
    have h2 := int_sq_nonneg x.im
    have hre : x.re = 0 := int_sq_eq_zero (by omega)
    have him : x.im = 0 := int_sq_eq_zero (by omega)
    exact ext hre him
  · rintro rfl; rfl

theorem norm_pos {x : GInt} (hx : x ≠ 0) : 0 < norm x := by
  have hnn := norm_nonneg x
  have hnz : norm x ≠ 0 := fun h0 => hx ((norm_eq_zero_iff x).mp h0)
  omega

theorem norm_mul (x y : GInt) : norm (x * y) = norm x * norm y := by
  unfold norm; simp; grind

theorem norm_neg (x : GInt) : norm (-x) = norm x := by
  unfold norm; simp; grind

theorem norm_conj (x : GInt) : norm (conj x) = norm x := by
  unfold norm; simp; grind

theorem norm_ofInt (n : Int) : norm (ofInt n) = n * n := by
  unfold norm; simp

theorem norm_pow (x : GInt) : ∀ k : Nat, norm (x ^ k) = (norm x) ^ k
  | 0 => by simp [norm]
  | k + 1 => by rw [pow_succ, norm_mul, norm_pow x k, Int.pow_succ]

theorem mul_eq_zero {x y : GInt} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have hn : norm x * norm y = 0 := by rw [← norm_mul, h]; rfl
  rcases Int.mul_eq_zero.mp hn with hx | hy
  · exact .inl ((norm_eq_zero_iff x).mp hx)
  · exact .inr ((norm_eq_zero_iff y).mp hy)

theorem mul_left_cancel {a x y : GInt} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have hsub : a * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  rcases mul_eq_zero hsub with h0 | h0
  · exact absurd h0 ha
  · apply ext
    · have : (x - y).re = 0 := congrArg GInt.re h0; simp at this; omega
    · have : (x - y).im = 0 := congrArg GInt.im h0; simp at this; omega

/-! ### Divisibility, Units `{1, -1, i, -i}`, and Centered Euclidean GCD in Z[i] -/

def DvdG (a b : GInt) : Prop := ∃ c : GInt, b = a * c

infix:50 " ∣₉ " => DvdG

theorem dvdG_refl (a : GInt) : a ∣₉ a := ⟨1, (mul_one a).symm⟩
theorem dvdG_zero (a : GInt) : a ∣₉ 0 := ⟨0, (mul_zero a).symm⟩

theorem dvdG_trans {a b c : GInt} (h1 : a ∣₉ b) (h2 : b ∣₉ c) : a ∣₉ c := by
  rcases h1 with ⟨u, rfl⟩; rcases h2 with ⟨v, rfl⟩
  exact ⟨u * v, mul_assoc a u v⟩

theorem dvdG_add {a x y : GInt} (hx : a ∣₉ x) (hy : a ∣₉ y) : a ∣₉ (x + y) := by
  rcases hx with ⟨u, rfl⟩; rcases hy with ⟨v, rfl⟩
  exact ⟨u + v, (left_distrib a u v).symm⟩

theorem dvdG_neg {a x : GInt} (hx : a ∣₉ x) : a ∣₉ (-x) := by
  rcases hx with ⟨u, rfl⟩; exact ⟨-u, (mul_neg a u).symm⟩

theorem dvdG_sub {a x y : GInt} (hx : a ∣₉ x) (hy : a ∣₉ y) : a ∣₉ (x - y) := by
  rw [sub_eq_add_neg]; exact dvdG_add hx (dvdG_neg hy)

theorem dvdG_mul_right {a b : GInt} (c : GInt) (h : a ∣₉ b) : a ∣₉ (b * c) := by
  rcases h with ⟨u, rfl⟩; exact ⟨u * c, mul_assoc a u c⟩

theorem dvdG_mul_left {a b : GInt} (c : GInt) (h : a ∣₉ b) : a ∣₉ (c * b) := by
  rw [mul_comm]; exact dvdG_mul_right c h

theorem norm_dvd_of_dvdG {a b : GInt} (h : a ∣₉ b) : norm a ∣ norm b := by
  rcases h with ⟨c, rfl⟩; exact ⟨norm c, norm_mul a c⟩

def IsUnitG (u : GInt) : Prop := ∃ v : GInt, u * v = 1

theorem isUnitG_iff_norm_eq_one (u : GInt) : IsUnitG u ↔ norm u = 1 := by
  constructor
  · rintro ⟨v, huv⟩
    have hn : norm u * norm v = 1 := by rw [← norm_mul, huv]; rfl
    have h1 := norm_nonneg u
    have h2 := norm_nonneg v
    have hle1 : norm u ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ norm u := by omega
      have hv1 : 1 ≤ norm v := by
        by_contra hv0
        have h0 : norm v = 0 := by omega
        rw [h0] at hn; omega
      have := Int.mul_le_mul hge2 hv1 (by decide) (by omega)
      omega
    have hne0 : norm u ≠ 0 := by intro h0; rw [h0] at hn; simp at hn
    omega
  · intro hn
    exact ⟨conj u, by rw [mul_conj, hn]; rfl⟩

theorem isUnitG_mul {u v : GInt} (hu : IsUnitG u) (hv : IsUnitG v) : IsUnitG (u * v) := by
  rw [isUnitG_iff_norm_eq_one] at *; rw [norm_mul, hu, hv]; rfl

theorem isUnitG_of_mul_isUnitG_left {u v : GInt} (h : IsUnitG (u * v)) : IsUnitG u := by
  rcases h with ⟨w, hw⟩; exact ⟨v * w, by rw [← mul_assoc, hw]⟩

theorem isUnitG_pow {u : GInt} (hu : IsUnitG u) : ∀ k : Nat, IsUnitG (u ^ k)
  | 0 => ⟨1, rfl⟩
  | k + 1 => isUnitG_mul (isUnitG_pow hu k) hu

theorem unit_cases {u : GInt} (hu : IsUnitG u) :
    u = 1 ∨ u = -1 ∨ u = iu ∨ u = -iu := by
  have hn : norm u = 1 := (isUnitG_iff_norm_eq_one u).mp hu
  unfold norm at hn
  have h1 := int_sq_nonneg u.re
  have h2 := int_sq_nonneg u.im
  have ha_le : u.re ≤ 1 ∧ -1 ≤ u.re := by
    constructor
    · by_contra hgt; have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) (by omega : 2 ≤ u.re); omega
    · by_contra hlt; have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) (by omega : u.re ≤ -2); omega
  have hb_le : u.im ≤ 1 ∧ -1 ≤ u.im := by
    constructor
    · by_contra hgt; have := int_sq_ge_of_ge (by decide : (0 : Int) ≤ 2) (by omega : 2 ≤ u.im); omega
    · by_contra hlt; have := int_sq_ge_of_le_neg (by decide : (0 : Int) ≤ 2) (by omega : u.im ≤ -2); omega
  rcases u with ⟨a, b⟩
  simp at hn ha_le hb_le
  have ha_c : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb_c : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha_c with rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl <;> try omega
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr rfl))
  · exact .inr (.inr (.inl rfl))
  · exact .inl rfl

theorem norm_ge_two_of_nonunit {z : GInt} (hz : z ≠ 0) (hnu : ¬IsUnitG z) :
    2 ≤ norm z := by
  have hp := norm_pos hz
  have hne1 : norm z ≠ 1 := fun h1 => hnu ((isUnitG_iff_norm_eq_one z).mpr h1)
  omega

def cdiv (u N : Int) : Int := (u + N / 2) / N

theorem cdiv_rem_twosq_le (u N : Int) (hN : 0 < N) :
    (2 * (u - N * cdiv u N)) * (2 * (u - N * cdiv u N)) ≤ N * N := by
  unfold cdiv
  have hN_ne : N ≠ 0 := by omega
  have hdiv := Int.mul_ediv_add_emod (u + N / 2) N
  let m := (u + N / 2) % N
  have hm_lo : 0 ≤ m := Int.emod_nonneg (u + N / 2) hN_ne
  have hm_hi : m < N := Int.emod_lt_of_pos (u + N / 2) hN
  have hhalf := Int.mul_ediv_add_emod N 2
  have hrem : u - N * ((u + N / 2) / N) = m - N / 2 := by dsimp [m]; omega
  rw [hrem]
  apply int_sq_le_of_abs_le (by omega)
  · omega
  · omega

def quo (a b : GInt) : GInt :=
  let n := norm b
  if n = 0 then 0
  else ⟨cdiv (a * conj b).re n, cdiv (a * conj b).im n⟩

def rem (a b : GInt) : GInt := a - b * quo a b

theorem quo_add_rem (a b : GInt) : b * quo a b + rem a b = a := by
  unfold rem; apply ext <;> simp <;> omega

theorem norm_rem_lt (a b : GInt) (hb : b ≠ 0) : norm (rem a b) < norm b := by
  have hn_pos : 0 < norm b := norm_pos hb
  have hn_ne : norm b ≠ 0 := by omega
  let N := norm b
  let u := a * conj b
  let r1 := u.re - N * cdiv u.re N
  let r2 := u.im - N * cdiv u.im N
  have hprod : rem a b * conj b = ⟨r1, r2⟩ := by
    have hrem_mul : rem a b * conj b = u - (b * conj b) * quo a b := by
      unfold rem
      have : (a - b * quo a b) * conj b = a * conj b - (b * conj b) * quo a b := by
        apply ext <;> simp <;> grind
      exact this
    rw [hrem_mul, mul_conj]
    unfold quo
    apply ext <;> simp [hn_ne, u, N, r1, r2]
  have hs1 : (2 * r1) * (2 * r1) ≤ N * N := cdiv_rem_twosq_le u.re N hn_pos
  have hs2 : (2 * r2) * (2 * r2) ≤ N * N := cdiv_rem_twosq_le u.im N hn_pos
  have hN2_pos : 1 ≤ N * N := by
    have := Int.mul_le_mul (by omega : 1 ≤ N) (by omega : 1 ≤ N) (by decide) (by omega)
    omega
  have h4 : 4 * (r1 * r1 + r2 * r2) < 4 * (N * N) := by
    have hid : 4 * (r1 * r1 + r2 * r2) = (2 * r1) * (2 * r1) + (2 * r2) * (2 * r2) := by grind
    omega
  have hnorm_prod : norm (rem a b) * N < N * N := by
    have heq : norm (rem a b) * N = norm (rem a b * conj b) := by
      rw [norm_mul, norm_conj]
    rw [heq, hprod]
    unfold norm; simp; omega
  by_contra hge
  have hge2 : N ≤ norm (rem a b) := by omega
  have hmul : N * N ≤ norm (rem a b) * N :=
    Int.mul_le_mul_of_nonneg_right hge2 (by omega)
  omega

theorem exists_bezout_gcd (a b : GInt) :
    ∃ g u v : GInt, (g ∣₉ a) ∧ (g ∣₉ b) ∧ (u * a + v * b = g) := by
  have wf : ∀ n : Nat, ∀ a b : GInt, (norm b).toNat = n →
      ∃ g u v : GInt, (g ∣₉ a) ∧ (g ∣₉ b) ∧ (u * a + v * b = g) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hbn
      by_cases hb : b = 0
      · subst hb
        exact ⟨a, 1, 0, dvdG_refl a, dvdG_zero a, by rw [one_mul, zero_mul, add_zero]⟩
      · let r := rem a b
        let q := quo a b
        have hlt_int : norm r < norm b := norm_rem_lt a b hb
        have hr_nn := norm_nonneg r
        have hb_pos := norm_pos hb
        have hlt_nat : (norm r).toNat < n := by omega
        obtain ⟨g, u1, v1, hgb, hgr, hbez⟩ := ih (norm r).toNat hlt_nat b r rfl
        have hga : g ∣₉ a := by
          rw [← quo_add_rem a b]
          exact dvdG_add (dvdG_mul_right q hgb) hgr
        refine ⟨g, v1, u1 - v1 * q, hga, hgb, ?_⟩
        rw [← hbez]
        have hrem_def : r = a - b * q := rfl
        rw [hrem_def]
        apply ext <;> simp <;> grind
  exact wf (norm b).toNat a b rfl

def IsCoprimeG (a b : GInt) : Prop := ∃ u v : GInt, u * a + v * b = 1

theorem isCoprimeG_symm {a b : GInt} (h : IsCoprimeG a b) : IsCoprimeG b a := by
  rcases h with ⟨u, v, huv⟩; exact ⟨v, u, by rw [add_comm, huv]⟩

theorem isCoprimeG_iff_no_common_nonunit (a b : GInt) :
    IsCoprimeG a b ↔ ∀ d : GInt, (d ∣₉ a) → (d ∣₉ b) → IsUnitG d := by
  constructor
  · rintro ⟨u, v, huv⟩ d ⟨ca, rfl⟩ ⟨cb, rfl⟩
    refine ⟨u * ca + v * cb, ?_⟩
    have : d * (u * ca + v * cb) = u * (d * ca) + v * (d * cb) := by
      apply ext <;> simp <;> grind
    rw [this, huv]
  · intro hcommon
    obtain ⟨g, u, v, hga, hgb, hbez⟩ := exists_bezout_gcd a b
    obtain ⟨w, hgw⟩ := hcommon g hga hgb
    refine ⟨w * u, w * v, ?_⟩
    have : (w * u) * a + (w * v) * b = g * w := by
      rw [← hbez]; apply ext <;> simp <;> grind
    rw [this, hgw]

theorem euclid_dvdG {a b c : GInt} (hcop : IsCoprimeG a b) (hdvd : a ∣₉ (b * c)) :
    a ∣₉ c := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨k, hbc⟩
  refine ⟨u * c + v * k, ?_⟩
  have h1 : c = (u * a + v * b) * c := by rw [huv, one_mul]
  have h2 : (u * a + v * b) * c = a * (u * c) + (b * c) * v := by
    apply ext <;> simp <;> grind
  have h3 : a * (u * c) + (a * k) * v = a * (u * c + v * k) := by
    apply ext <;> simp <;> grind
  calc
    c = (u * a + v * b) * c := h1
    _ = a * (u * c) + (b * c) * v := h2
    _ = a * (u * c) + (a * k) * v := by rw [hbc]
    _ = a * (u * c + v * k) := h3

theorem isCoprimeG_mul_left {a b c : GInt} (hab : IsCoprimeG a c) (hbc : IsCoprimeG b c) :
    IsCoprimeG (a * b) c := by
  rcases hab with ⟨u1, v1, h1⟩
  rcases hbc with ⟨u2, v2, h2⟩
  refine ⟨u1 * u2, u1 * a * v2 + v1 * v2 * c + v1 * u2 * b, ?_⟩
  have : (u1 * u2) * (a * b) + (u1 * a * v2 + v1 * v2 * c + v1 * u2 * b) * c =
      (u1 * a + v1 * c) * (u2 * b + v2 * c) := by
    apply ext <;> simp <;> grind
  rw [this, h1, h2, one_mul]

theorem isCoprimeG_mul_right {a b c : GInt} (hab : IsCoprimeG a b) (hac : IsCoprimeG a c) :
    IsCoprimeG a (b * c) :=
  isCoprimeG_symm (isCoprimeG_mul_left (isCoprimeG_symm hab) (isCoprimeG_symm hac))

theorem isCoprimeG_pow_right {a b : GInt} (h : IsCoprimeG a b) : ∀ k : Nat, IsCoprimeG a (b ^ k)
  | 0 => ⟨0, 1, by change 0 * a + 1 * 1 = 1; rw [zero_mul, one_mul, zero_add]⟩
  | k + 1 => by rw [pow_succ]; exact isCoprimeG_mul_right (isCoprimeG_pow_right h k) h

theorem isCoprimeG_pow_left {a b : GInt} (h : IsCoprimeG a b) : ∀ k : Nat, IsCoprimeG (a ^ k) b
  | 0 => ⟨1, 0, by change 1 * 1 + 0 * b = 1; rw [one_mul, zero_mul, add_zero]⟩
  | k + 1 => by rw [pow_succ]; exact isCoprimeG_mul_left (isCoprimeG_pow_left h k) h

def IrreducibleG (p : GInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitG p ∧ ∀ x y : GInt, p = x * y → IsUnitG x ∨ IsUnitG y

def PrimeG (p : GInt) : Prop :=
  p ≠ 0 ∧ ¬IsUnitG p ∧ ∀ a b : GInt, (p ∣₉ (a * b)) → (p ∣₉ a) ∨ (p ∣₉ b)

theorem primeG_of_irreducibleG {p : GInt} (hirr : IrreducibleG p) : PrimeG p := by
  rcases hirr with ⟨hp0, hpnu, hfac⟩
  refine ⟨hp0, hpnu, ?_⟩
  intro a b hab
  by_cases hpa : p ∣₉ a
  · exact .inl hpa
  · right
    have hcop : IsCoprimeG p a := by
      rw [isCoprimeG_iff_no_common_nonunit]
      intro d ⟨k, hpk⟩ hda
      rcases hfac d k hpk with hdu | hku
      · exact hdu
      · exfalso
        rcases hku with ⟨kinv, hkinv⟩
        have hpd : p ∣₉ d := ⟨kinv, by rw [hpk, mul_assoc, hkinv, mul_one]⟩
        exact hpa (dvdG_trans hpd hda)
    exact euclid_dvdG hcop hab

theorem primeG_dvd_pow {p a : GInt} (hp : PrimeG p) : ∀ k : Nat, (p ∣₉ (a ^ k)) → (p ∣₉ a)
  | 0 => fun ⟨c, hc⟩ => absurd ⟨c, hc.symm⟩ hp.2.1
  | k + 1 => fun h => by
    rw [pow_succ] at h
    rcases hp.2.2 (a ^ k) a h with hk | ha
    · exact primeG_dvd_pow hp k hk
    · exact ha

theorem exists_primeG_dvd {c : GInt} (hc0 : c ≠ 0) (hcnu : ¬IsUnitG c) :
    ∃ p : GInt, PrimeG p ∧ (p ∣₉ c) := by
  have wf : ∀ n : Nat, ∀ c : GInt, (norm c).toNat = n → c ≠ 0 → ¬IsUnitG c →
      ∃ p : GInt, PrimeG p ∧ (p ∣₉ c) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c hcn hc0 hcnu
      by_cases hirr : IrreducibleG c
      · exact ⟨c, primeG_of_irreducibleG hirr, dvdG_refl c⟩
      · unfold IrreducibleG at hirr
        have hsplit : ∃ x y : GInt, c = x * y ∧ ¬IsUnitG x ∧ ¬IsUnitG y := by
          by_contra hall
          apply hirr
          refine ⟨hc0, hcnu, ?_⟩
          intro x y hxy
          by_contra hneither
          exact hall ⟨x, y, hxy, fun hx => hneither (.inl hx), fun hy => hneither (.inr hy)⟩
        rcases hsplit with ⟨x, y, rfl, hxnu, hynu⟩
        have hx0 : x ≠ 0 := fun h0 => hc0 (by rw [h0, zero_mul])
        have hy0 : y ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
        have hnx : 2 ≤ norm x := norm_ge_two_of_nonunit hx0 hxnu
        have hny : 2 ≤ norm y := norm_ge_two_of_nonunit hy0 hynu
        have hlt_int : norm x < norm (x * y) := by
          rw [norm_mul]
          have : norm x * 2 ≤ norm x * norm y :=
            Int.mul_le_mul_of_nonneg_left hny (by omega)
          omega
        have hlt_nat : (norm x).toNat < n := by omega
        obtain ⟨p, hp, hpx⟩ := ih (norm x).toNat hlt_nat x rfl hx0 hxnu
        exact ⟨p, hp, dvdG_mul_right y hpx⟩
  exact wf (norm c).toNat c rfl hc0 hcnu

theorem one_pow : ∀ k : Nat, (1 : GInt) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow k, mul_one]

/-- UFD Coprime `k`-th Power Splitting Theorem in `Z[i]`. -/
theorem coprimeG_mul_eq_unit_mul_pow {a b u c : GInt} {k : Nat}
    (hk : 1 ≤ k) (hcop : IsCoprimeG a b) (hu : IsUnitG u) (heq : a * b = u * (c ^ k)) :
    ∃ u1 a1 u2 b1 : GInt,
      IsUnitG u1 ∧ IsUnitG u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0k : (0 : GInt) ^ k = 0 := by
      cases k with
      | zero => omega
      | succ m => rw [pow_succ, mul_zero]
    rw [h0k, mul_zero] at heq
    rcases mul_eq_zero heq with rfl | rfl
    · have hbu : IsUnitG b := by
        rcases hcop with ⟨x, y, hxy⟩; rw [mul_zero, zero_add] at hxy
        exact ⟨y, by rw [mul_comm, hxy]⟩
      exact ⟨1, 0, b, 1, ⟨1, one_mul 1⟩, hbu,
             by rw [h0k, mul_zero], by rw [one_pow, mul_one]⟩
    · have hau : IsUnitG a := by
        rcases hcop with ⟨x, y, hxy⟩; rw [mul_zero, add_zero] at hxy
        exact ⟨x, by rw [mul_comm, hxy]⟩
      exact ⟨a, 1, 1, 0, hau, ⟨1, one_mul 1⟩,
             by rw [one_pow, mul_one], by rw [h0k, mul_zero]⟩
  · have wf : ∀ n : Nat, ∀ a b u c : GInt, (norm c).toNat = n → c ≠ 0 →
        IsCoprimeG a b → IsUnitG u → a * b = u * (c ^ k) →
        ∃ u1 a1 u2 b1 : GInt,
          IsUnitG u1 ∧ IsUnitG u2 ∧ a = u1 * (a1 ^ k) ∧ b = u2 * (b1 ^ k) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro a b u c hcn hc0 hcop hu heq
        by_cases hc_unit : IsUnitG c
        · have hab_unit : IsUnitG (a * b) := by
            rw [heq]; exact isUnitG_mul hu (isUnitG_pow hc_unit k)
          have hau : IsUnitG a := isUnitG_of_mul_isUnitG_left hab_unit
          have hbu : IsUnitG b := isUnitG_of_mul_isUnitG_left (by rw [mul_comm]; exact hab_unit)
          exact ⟨a, 1, b, 1, hau, hbu,
                 by rw [one_pow, mul_one], by rw [one_pow, mul_one]⟩
        · obtain ⟨p, hp, c', rfl⟩ := exists_primeG_dvd hc0 hc_unit
          have hc'0 : c' ≠ 0 := fun h0 => hc0 (by rw [h0, mul_zero])
          have hnp : 2 ≤ norm p := norm_ge_two_of_nonunit hp.1 hp.2.1
          have hnc' : 1 ≤ norm c' := norm_pos hc'0
          have hlt_int : norm c' < norm (p * c') := by
            rw [norm_mul]
            have : 2 * norm c' ≤ norm p * norm c' :=
              Int.mul_le_mul_of_nonneg_right hnp (by omega)
            omega
          have hlt_nat : (norm c').toNat < n := by omega
          have hpk_dvd_ab : (p ^ k) ∣₉ (a * b) := by
            refine ⟨u * (c' ^ k), ?_⟩
            rw [heq, mul_pow]; apply ext <;> simp <;> grind
          have hp_dvd_ab : p ∣₉ (a * b) := by
            have hp_dvd_pk : p ∣₉ (p ^ k) := by
              cases k with
              | zero => omega
              | succ m => exact ⟨p ^ m, by rw [pow_succ, mul_comm]⟩
            exact dvdG_trans hp_dvd_pk hpk_dvd_ab
          have hpk0 : p ^ k ≠ 0 := by
            intro h0
            have hn0 : norm (p ^ k) = 0 := by rw [h0]; rfl
            rw [norm_pow] at hn0
            have hp_pos : 0 < (norm p) ^ k := int_pow_pos (by omega) k
            omega
          rcases hp.2.2 a b hp_dvd_ab with hpa | hpb
          · have hcop_pb : IsCoprimeG p b := by
              rw [isCoprimeG_iff_no_common_nonunit]
              intro d hdp hdb
              exact (isCoprimeG_iff_no_common_nonunit a b).mp hcop d (dvdG_trans hdp hpa) hdb
            have hcop_pkb : IsCoprimeG (p ^ k) b := isCoprimeG_pow_left hcop_pb k
            obtain ⟨a', rfl⟩ := euclid_dvdG hcop_pkb (by rw [mul_comm]; exact hpk_dvd_ab)
            have heq' : a' * b = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a' * b) = ((p ^ k) * a') * b := (mul_assoc _ _ _).symm
              rw [this, heq, mul_pow]; apply ext <;> simp <;> grind
            have hcop' : IsCoprimeG a' b := by
              rw [isCoprimeG_iff_no_common_nonunit]
              intro d hda' hdb
              exact (isCoprimeG_iff_no_common_nonunit ((p ^ k) * a') b).mp hcop d
                (dvdG_mul_left (p ^ k) hda') hdb
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a' b u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, p * a1, u2, b1, hu1, hu2, ?_, rfl⟩
            rw [mul_pow]; apply ext <;> simp <;> grind
          · have hcop_pa : IsCoprimeG p a := by
              rw [isCoprimeG_iff_no_common_nonunit]
              intro d hdp hda
              exact (isCoprimeG_iff_no_common_nonunit a b).mp hcop d hda (dvdG_trans hdp hpb)
            have hcop_pka : IsCoprimeG (p ^ k) a := isCoprimeG_pow_left hcop_pa k
            obtain ⟨b', rfl⟩ := euclid_dvdG hcop_pka hpk_dvd_ab
            have heq' : a * b' = u * (c' ^ k) := by
              apply mul_left_cancel hpk0
              have : (p ^ k) * (a * b') = a * ((p ^ k) * b') := by
                apply ext <;> simp <;> grind
              rw [this, heq, mul_pow]; apply ext <;> simp <;> grind
            have hcop' : IsCoprimeG a b' := by
              rw [isCoprimeG_iff_no_common_nonunit]
              intro d hda hdb'
              exact (isCoprimeG_iff_no_common_nonunit a ((p ^ k) * b')).mp hcop d
                hda (dvdG_mul_left (p ^ k) hdb')
            obtain ⟨u1, a1, u2, b1, hu1, hu2, rfl, rfl⟩ :=
              ih (norm c').toNat hlt_nat a b' u c' rfl hc'0 hcop' hu heq'
            refine ⟨u1, a1, u2, p * b1, hu1, hu2, rfl, ?_⟩
            rw [mul_pow]; apply ext <;> simp <;> grind
    exact wf (norm c).toNat a b u c rfl hc0 hcop hu heq

theorem unit_pow_four {u : GInt} (hu : IsUnitG u) : u ^ (4 : Nat) = 1 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl <;> decide

theorem unit_pow_mod4 {u : GInt} (hu : IsUnitG u) (k : Nat) :
    u ^ k = u ^ (k % 4) := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  conv => lhs; rw [hdiv]
  rw [pow_add, pow_mul, unit_pow_four hu, one_pow, one_mul]

/-- Every unit `u ∈ {1, -1, i, -i}` in `Z[i]` is an exact `k`-th power for every odd `k`. -/
theorem unit_is_odd_pow {u : GInt} {k : Nat}
    (hu : IsUnitG u) (hk_odd : k % 2 = 1) :
    ∃ v : GInt, IsUnitG v ∧ u = v ^ k := by
  refine ⟨u ^ k, isUnitG_pow hu k, ?_⟩
  rw [← pow_mul, unit_pow_mod4 hu (k * k)]
  have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
  have hkk : (k * k) % 4 = 1 := by
    rw [Nat.mul_mod]
    rcases hk4 with h | h <;> rw [h] <;> decide
  rw [hkk, pow_one]

end GInt

/-! ### Elementary Prime and Coprime Power Splitting in `Nat` -/

namespace IntUFD

def IsNatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem exists_nat_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsNatPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsNatPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · unfold IsNatPrime at hp
      have hcomp : ∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n := by
        by_contra hnone
        apply hp
        refine ⟨hn, ?_⟩
        intro d hdn
        have hd_pos : 0 < d := by
          by_contra hd0
          have h0 : d = 0 := by omega
          subst h0
          rcases hdn with ⟨k, hk⟩
          omega
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
        by_cases hd1 : d = 1
        · exact .inl hd1
        · by_cases hdn_eq : d = n
          · exact .inr hdn_eq
          · exfalso; exact hnone ⟨d, hdn, by omega, by omega⟩
      rcases hcomp with ⟨d, hdn, hd2, hdlt⟩
      obtain ⟨p, hpp, hpd⟩ := ih d hdlt hd2
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

theorem nat_coprime_dvd_of_dvd_mul {a b c : Nat} (hcop : Nat.Coprime a b) (hd : a ∣ b * c) :
    a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hcop hd

theorem nat_prime_dvd_mul {p a b : Nat} (hp : IsNatPrime p) (hd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact .inl hpa
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      have hgp_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hgp_dvd_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
      rcases hp.2 (Nat.gcd p a) hgp_dvd_p with h1 | hpeq
      · exact h1
      · exfalso; rw [← hpeq] at hpa; exact hpa hgp_dvd_a
    exact nat_coprime_dvd_of_dvd_mul hcop hd

theorem nat_prime_dvd_pow {p a : Nat} (hp : IsNatPrime p) : ∀ k : Nat, p ∣ a ^ k → p ∣ a
  | 0 => fun h => by
    have h1 : p ∣ 1 := by simpa using h
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) h1
    have hp2 := hp.1
    omega
  | k + 1 => fun h => by
    rw [Nat.pow_succ] at h
    rcases nat_prime_dvd_mul hp h with hk | ha
    · exact nat_prime_dvd_pow hp k hk
    · exact ha

/-- Coprime `k`-th power splitting in `Nat`: if `gcd(a, b) = 1` and `a * b = c ^ k` (`k ≥ 1`),
    then `a = a1 ^ k` and `b = b1 ^ k`. -/
theorem nat_coprime_mul_eq_pow {a b c k : Nat} (hk : 1 ≤ k)
    (hcop : Nat.Coprime a b) (heq : a * b = c ^ k) :
    ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
  have wf : ∀ m : Nat, ∀ a b : Nat, Nat.Coprime a b → a * b = m ^ k →
      ∃ a1 b1 : Nat, a = a1 ^ k ∧ b = b1 ^ k := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro a b hcop heq
      by_cases hm0 : m = 0
      · subst hm0
        have h0k : 0 ^ k = 0 := Nat.zero_pow (by omega)
        rw [h0k] at heq
        rcases Nat.mul_eq_zero.mp heq with rfl | rfl
        · have hb1 : b = 1 := by simpa [Nat.Coprime] using hcop
          subst hb1
          exact ⟨0, 1, h0k.symm, (Nat.one_pow k).symm⟩
        · have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
          subst ha1
          exact ⟨1, 0, (Nat.one_pow k).symm, h0k.symm⟩
      · by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.one_pow] at heq
          have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right heq
          have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left heq
          subst ha1; subst hb1
          exact ⟨1, 1, (Nat.one_pow k).symm, (Nat.one_pow k).symm⟩
        · have hm2 : 2 ≤ m := by omega
          obtain ⟨p, hp, c', rfl⟩ := exists_nat_prime_dvd hm2
          have hp2 : 2 ≤ p := hp.1
          have hc'pos : 0 < c' := by
            by_contra h0
            have hz : c' = 0 := by omega
            subst hz; omega
          have hc'_lt : c' < p * c' := by
            have : 1 * c' < p * c' := Nat.mul_lt_mul_of_pos_right (by omega) hc'pos
            omega
          have hpk_dvd : p ^ k ∣ a * b := ⟨c' ^ k, by rw [heq, Nat.mul_pow]⟩
          have hp_dvd : p ∣ a * b := by
            have : p ∣ p ^ k := ⟨p ^ (k - 1), by
              cases k with
              | zero => omega
              | succ r => simp [Nat.pow_succ, Nat.mul_comm]⟩
            exact Nat.dvd_trans this hpk_dvd
          have hpk_pos : 0 < p ^ k := Nat.pow_pos (by omega)
          rcases nat_prime_dvd_mul hp hp_dvd with hpa | hpb
          · have hcop_pb : Nat.Coprime p b := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p b ∣ p := Nat.gcd_dvd_left p b
              have hg_b : Nat.gcd p b ∣ b := Nat.gcd_dvd_right p b
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hga : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa (by rwa [← hpeq])
                rw [hcop] at hga
                have := Nat.le_of_dvd (by decide) hga
                omega
            have hcop_pkb : Nat.Coprime (p ^ k) b := Nat.Coprime.pow_left k hcop_pb
            obtain ⟨a', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pkb (by rw [Nat.mul_comm]; exact hpk_dvd)
            have heq' : a' * b = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a' * b) = (p ^ k * a') * b := (Nat.mul_assoc _ _ _).symm
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a' b :=
              Nat.Coprime.coprime_dvd_left (⟨p ^ k, Nat.mul_comm _ _⟩ : a' ∣ p ^ k * a') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a' b hcop' heq'
            exact ⟨p * a1, b1, (Nat.mul_pow p a1 k).symm, rfl⟩
          · have hcop_pa : Nat.Coprime p a := by
              unfold Nat.Coprime
              have hg_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
              have hg_a : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
              rcases hp.2 _ hg_p with h1 | hpeq
              · exact h1
              · exfalso
                have hgb : p ∣ Nat.gcd a b := Nat.dvd_gcd (by rwa [← hpeq]) hpb
                rw [hcop] at hgb
                have := Nat.le_of_dvd (by decide) hgb
                omega
            have hcop_pka : Nat.Coprime (p ^ k) a := Nat.Coprime.pow_left k hcop_pa
            obtain ⟨b', rfl⟩ := nat_coprime_dvd_of_dvd_mul hcop_pka hpk_dvd
            have heq' : a * b' = c' ^ k := by
              apply Nat.eq_of_mul_eq_mul_left hpk_pos
              calc
                p ^ k * (a * b') = a * (p ^ k * b') := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (p ^ k) a, Nat.mul_assoc]
                _ = (p * c') ^ k := heq
                _ = p ^ k * c' ^ k := Nat.mul_pow p c' k
            have hcop' : Nat.Coprime a b' :=
              Nat.Coprime.coprime_dvd_right (⟨p ^ k, Nat.mul_comm _ _⟩ : b' ∣ p ^ k * b') hcop
            obtain ⟨a1, b1, rfl, rfl⟩ := ih c' hc'_lt a b' hcop' heq'
            exact ⟨a1, p * b1, rfl, (Nat.mul_pow p b1 k).symm⟩
  exact wf c a b hcop heq

/-- Integer Bézout identity from `Nat.Coprime`. -/
theorem int_bezout_of_nat_coprime : ∀ a b : Nat, Nat.Coprime a b →
    ∃ x y : Int, x * (a : Int) + y * (b : Int) = 1 := by
  intro a b
  have wf : ∀ s : Nat, ∀ a b : Nat, a + b = s → Nat.Coprime a b →
      ∃ x y : Int, x * (a : Int) + y * (b : Int) = 1 := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro a b hs hcop
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by simpa [Nat.Coprime] using hcop
        subst hb1
        exact ⟨0, 1, by decide⟩
      · by_cases hb0 : b = 0
        · subst hb0
          have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
          subst ha1
          exact ⟨1, 0, by decide⟩
        · by_cases hab : a ≤ b
          · by_cases heq : a = b
            · subst heq
              have ha1 : a = 1 := by simpa [Nat.Coprime, Nat.gcd_self] using hcop
              subst ha1
              exact ⟨1, 0, by decide⟩
            · have hcop' : Nat.Coprime a (b - a) := by
                unfold Nat.Coprime
                let g := Nat.gcd a (b - a)
                have hd1 : g ∣ a := Nat.gcd_dvd_left a (b - a)
                have hd2 : g ∣ (b - a) := Nat.gcd_dvd_right a (b - a)
                have hdb : g ∣ b := by
                  have hsum : g ∣ (b - a) + a := Nat.dvd_add hd2 hd1
                  have hba_eq : (b - a) + a = b := by omega
                  rwa [hba_eq] at hsum
                have hdg : g ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hdb
                rw [hcop] at hdg
                exact Nat.eq_one_of_dvd_one hdg
              obtain ⟨x1, y1, hxy⟩ := ih (a + (b - a)) (by omega) a (b - a) rfl hcop'
              refine ⟨x1 - y1, y1, ?_⟩
              have hsub : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := by omega
              rw [hsub] at hxy
              grind
          · have hba : b ≤ a := by omega
            have hcop' : Nat.Coprime (a - b) b := by
              unfold Nat.Coprime
              let g := Nat.gcd (a - b) b
              have hd1 : g ∣ (a - b) := Nat.gcd_dvd_left (a - b) b
              have hd2 : g ∣ b := Nat.gcd_dvd_right (a - b) b
              have hda : g ∣ a := by
                have hsum : g ∣ (a - b) + b := Nat.dvd_add hd1 hd2
                have hab_eq : (a - b) + b = a := by omega
                rwa [hab_eq] at hsum
              have hdg : g ∣ Nat.gcd a b := Nat.dvd_gcd hda hd2
              rw [hcop] at hdg
              exact Nat.eq_one_of_dvd_one hdg
            obtain ⟨x1, y1, hxy⟩ := ih ((a - b) + b) (by omega) (a - b) b rfl hcop'
            refine ⟨x1, y1 - x1, ?_⟩
            have hsub : ((a - b : Nat) : Int) = (a : Int) - (b : Int) := by omega
            rw [hsub] at hxy
            grind
  intro hcop
  exact wf (a + b) a b rfl hcop

end IntUFD

open GInt IntUFD

/-! ### Primitive Pythagorean Parameterization and Mordell's Odd-Power Factorization -/

theorem nat_sq_mod2 (x : Nat) : (x * x) % 2 = x % 2 := by
  rw [Nat.mul_mod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with h | h <;> rw [h]

theorem nat_odd_pow {x : Nat} (hx : x % 2 = 1) : ∀ k : Nat, (x ^ k) % 2 = 1
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, nat_odd_pow hx k, hx]

theorem nat_cast_pow (c : Nat) : ∀ k : Nat, ((c ^ k : Nat) : Int) = (c : Int) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Int.pow_succ, ← nat_cast_pow c k]
    simp

theorem natAbs_sq_eq (x : Int) : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
  cases x with
  | ofNat n => simp [Int.natAbs]
  | negSucc n => simp [Int.natAbs]; grind

def IsPrimitivePythagorean (a b c : Nat) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a * a + b * b = c * c ∧ (∃ a0 : Nat, a = 2 * a0) ∧ Nat.Coprime a b

theorem nat_coprime_of_no_common_div {a b : Nat}
    (h : ∀ d : Nat, d ∣ a → d ∣ b → d = 1) : Nat.Coprime a b := by
  unfold Nat.Coprime
  exact h (Nat.gcd a b) (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

theorem nat_dvd_one_eq_one {d : Nat} (h : d ∣ 1) : d = 1 :=
  Nat.eq_one_of_dvd_one h

theorem primitive_pythagorean_param {a b c : Nat} (h : IsPrimitivePythagorean a b c) :
    b % 2 = 1 ∧ c % 2 = 1 ∧ Nat.Coprime b c ∧ Nat.Coprime a c ∧
    ∃ m n : Nat, 1 ≤ n ∧ n < m ∧ Nat.Coprime m n ∧ (m + n) % 2 = 1 ∧
      a = 2 * m * n ∧ b = m * m - n * n ∧ c = m * m + n * n := by
  rcases h with ⟨ha1, hb1, hc1, heq, ⟨a0, ha_even⟩, hcop_ab⟩
  have hb_odd : b % 2 = 1 := by
    by_contra hbe
    have h2b : 2 ∣ b := by omega
    have h2a : 2 ∣ a := ⟨a0, ha_even⟩
    have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
    rw [hcop_ab] at h2g
    have := Nat.le_of_dvd (by decide) h2g; omega
  have hc_odd : c % 2 = 1 := by
    have hsq : (a * a + b * b) % 2 = (c * c) % 2 := by rw [heq]
    have ha2 : (a * a) % 2 = 0 := by rw [nat_sq_mod2, ha_even]; omega
    have hb2 : (b * b) % 2 = 1 := by rw [nat_sq_mod2, hb_odd]
    rw [Nat.add_mod, ha2, hb2, nat_sq_mod2] at hsq
    omega
  have hcop_bc : Nat.Coprime b c := by
    apply nat_coprime_of_no_common_div
    intro d hdb hdc
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdb (by omega)
      obtain ⟨p, hp, hpd⟩ := exists_nat_prime_dvd (by omega : 2 ≤ d)
      have hpb : p ∣ b := Nat.dvd_trans hpd hdb
      have hpc : p ∣ c := Nat.dvd_trans hpd hdc
      have hpa2 : p ∣ a * a := by
        have hsub : a * a = c * c - b * b := by omega
        rw [hsub]
        exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hpc c) (Nat.dvd_mul_right_of_dvd hpb b)
      have hpa : p ∣ a := by
        rcases nat_prime_dvd_mul hp hpa2 with h1 | h1 <;> exact h1
      have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hcop_ab] at hpg
      have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  have hcop_ac : Nat.Coprime a c := by
    apply nat_coprime_of_no_common_div
    intro d hda hdc
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hda (by omega)
      obtain ⟨p, hp, hpd⟩ := exists_nat_prime_dvd (by omega : 2 ≤ d)
      have hpa : p ∣ a := Nat.dvd_trans hpd hda
      have hpc : p ∣ c := Nat.dvd_trans hpd hdc
      have hpb2 : p ∣ b * b := by
        have hsub : b * b = c * c - a * a := by omega
        rw [hsub]
        exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hpc c) (Nat.dvd_mul_right_of_dvd hpa a)
      have hpb : p ∣ b := by
        rcases nat_prime_dvd_mul hp hpb2 with h1 | h1 <;> exact h1
      have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hcop_ab] at hpg
      have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  have hbc_lt : b < c := by
    by_contra hge
    have hge' : c ≤ b := by omega
    have h1 : c * c ≤ b * b := Nat.mul_le_mul hge' hge'
    have h2 : 1 ≤ a * a := Nat.mul_le_mul ha1 ha1
    omega
  let u := (c + b) / 2
  let v := (c - b) / 2
  have hu_eq : 2 * u = c + b := by dsimp [u]; omega
  have hv_eq : 2 * v = c - b := by dsimp [v]; omega
  have huv_prod : u * v = a0 ^ (2 : Nat) := by
    have h4 : 4 * (u * v) = 4 * (a0 * a0) := by
      calc
        4 * (u * v) = (2 * u) * (2 * v) := by grind
        _ = (c + b) * (c - b) := by rw [hu_eq, hv_eq]
        _ = c * c - b * b := by
          rw [Nat.mul_sub_left_distrib, Nat.add_mul, Nat.add_mul]
          have hbc_mul : b * c = c * b := Nat.mul_comm b c
          omega
        _ = a * a := by omega
        _ = 4 * (a0 * a0) := by rw [ha_even]; grind
    have hp2 : a0 ^ (2 : Nat) = a0 * a0 := by simp [Nat.pow_succ]
    omega
  have hcop_uv : Nat.Coprime u v := by
    apply nat_coprime_of_no_common_div
    intro d hdu hdv
    have hdc : d ∣ c := by
      have hc_uv : u + v = c := by omega
      rw [← hc_uv]; exact Nat.dvd_add hdu hdv
    have hdb : d ∣ b := by
      have hb_uv : u - v = b := by omega
      rw [← hb_uv]; exact Nat.dvd_sub hdu hdv
    have hdg : d ∣ Nat.gcd b c := Nat.dvd_gcd hdb hdc
    rw [hcop_bc] at hdg
    exact nat_dvd_one_eq_one hdg
  obtain ⟨m, n, hm_sq, hn_sq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_uv huv_prod
  have hm2 : u = m * m := by simpa [Nat.pow_succ] using hm_sq
  have hn2 : v = n * n := by simpa [Nat.pow_succ] using hn_sq
  have hv_pos : 1 ≤ v := by omega
  have hn1 : 1 ≤ n := by
    by_contra hn0
    have hz : n = 0 := by omega
    have hv0 : v = 0 := by rw [hn2, hz]
    omega
  have hnm : n < m := by
    by_contra hge
    have hge' : m ≤ n := by omega
    have : m * m ≤ n * n := Nat.mul_le_mul hge' hge'
    omega
  have hcop_mn : Nat.Coprime m n := by
    apply nat_coprime_of_no_common_div
    intro d hdm hdn
    have hdu : d ∣ u := by rw [hm2]; exact Nat.dvd_trans hdm ⟨m, rfl⟩
    have hdv : d ∣ v := by rw [hn2]; exact Nat.dvd_trans hdn ⟨n, rfl⟩
    have hdg : d ∣ Nat.gcd u v := Nat.dvd_gcd hdu hdv
    rw [hcop_uv] at hdg
    exact nat_dvd_one_eq_one hdg
  have hc_mn : c = m * m + n * n := by omega
  have hb_mn : b = m * m - n * n := by omega
  have ha_mn : a = 2 * m * n := by
    have ha0_sq : a0 * a0 = (m * n) * (m * n) := by
      have : u * v = a0 * a0 := by simpa [Nat.pow_succ] using huv_prod
      rw [hm2, hn2] at this
      grind
    have ha0_eq : a0 = m * n := by
      by_contra hne
      rcases Nat.lt_trichotomy a0 (m * n) with hlt | heq' | hgt
      · have : a0 * a0 < (m * n) * (m * n) := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
        omega
      · exact hne heq'
      · have : (m * n) * (m * n) < a0 * a0 := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
        omega
    rw [ha_even, ha0_eq]; grind
  have hmn_odd : (m + n) % 2 = 1 := by
    have hsq1 : ((m + n) * (m + n)) % 2 = 1 := by
      have hid : (m + n) * (m + n) = c + a := by rw [hc_mn, ha_mn]; grind
      rw [hid, ha_even]; omega
    rwa [nat_sq_mod2] at hsq1
  exact ⟨hb_odd, hc_odd, hcop_bc, hcop_ac, m, n, hn1, hnm, hcop_mn, hmn_odd, ha_mn, hb_mn, hc_mn⟩

/-- Universal leg-square dominance: every primitive Pythagorean triple `(a, b, c)`
    satisfies `3 ≤ b`, `5 ≤ c`, and `c < b²`. -/
theorem ppt_c_lt_b_sq {a b c : Nat} (h : IsPrimitivePythagorean a b c) :
    3 ≤ b ∧ 5 ≤ c ∧ c < b * b := by
  obtain ⟨_, _, _, _, m, n, hn1, hnm, _, _, _, hb_mn, hc_mn⟩ := primitive_pythagorean_param h
  have hm2 : 2 ≤ m := by omega
  let d := m - n
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hm_eq : m = d + n := by dsimp [d]; omega
  have hb_fact : b = d * (m + n) := by
    have hsq_id : m * m = d * (m + n) + n * n := by
      rw [hm_eq]; grind
    omega
  have hb_ge_sum : m + n ≤ b := by
    rw [hb_fact]
    have : 1 * (m + n) ≤ d * (m + n) := Nat.mul_le_mul_right (m + n) hd1
    omega
  have hb3 : 3 ≤ b := by omega
  have hc5 : 5 ≤ c := by
    have hm_sq : 4 ≤ m * m := Nat.mul_le_mul hm2 hm2
    have hn_sq : 1 ≤ n * n := Nat.mul_le_mul hn1 hn1
    omega
  have hsum_sq : c < (m + n) * (m + n) := by
    have hid : (m + n) * (m + n) = (m * m + n * n) + 2 * (m * n) := by grind
    have hm1 : 1 ≤ m := by omega
    have hmn_pos : 1 ≤ m * n := Nat.mul_le_mul hm1 hn1
    rw [hc_mn]; omega
  have hb_sq : (m + n) * (m + n) ≤ b * b := Nat.mul_le_mul hb_ge_sum hb_ge_sum
  exact ⟨hb3, hc5, Nat.lt_of_lt_of_le hsum_sq hb_sq⟩

/-- Mordell's sum-of-two-squares odd-power factorization in `Z[i]`:
    if `U² + V² = c^k` with `gcd(U, V) = 1`, `U + V` odd, `c ≥ 5` odd, and `k` odd,
    then `U + V i = γ^k` in `Z[i]` with `N(γ) = c`, `gcd(|γ.re|, |γ.im|) = 1`,
    `|γ.re| ≥ 1`, `|γ.im| ≥ 1`, and `|γ.re| + |γ.im|` odd. -/
theorem mordell_sum_sq_eq_odd_pow {U V c k : Nat}
    (_hU : 1 ≤ U) (_hV : 1 ≤ V) (hcop : Nat.Coprime U V) (_huv_odd : (U + V) % 2 = 1)
    (hc5 : 5 ≤ c) (hc_odd : c % 2 = 1) (hk_odd : k % 2 = 1)
    (heq : U * U + V * V = c ^ k) :
    ∃ γ : GInt,
      (⟨(U : Int), (V : Int)⟩ : GInt) = γ ^ k ∧
      norm γ = (c : Int) ∧
      1 ≤ γ.re.natAbs ∧ 1 ≤ γ.im.natAbs ∧
      Nat.Coprime γ.re.natAbs γ.im.natAbs ∧
      (γ.re.natAbs + γ.im.natAbs) % 2 = 1 := by
  have hk1 : 1 ≤ k := by omega
  let z : GInt := ⟨(U : Int), (V : Int)⟩
  have hnorm_z : norm z = (c : Int) ^ k := by
    dsimp [z, norm]
    have hcast : (U : Int) * (U : Int) + (V : Int) * (V : Int) = ((U * U + V * V : Nat) : Int) := by
      simp
    rw [hcast, heq, nat_cast_pow]
  have hcop_zz : IsCoprimeG z (conj z) := by
    rw [isCoprimeG_iff_no_common_nonunit]
    intro d hdz hdcz
    obtain ⟨x, y, hbez⟩ := int_bezout_of_nat_coprime U V hcop
    have hd_2u : d ∣₉ ofInt (2 * (U : Int)) := by
      have : z + conj z = ofInt (2 * (U : Int)) := by
        dsimp [z, conj, ofInt]; apply GInt.ext <;> simp <;> omega
      rw [← this]; exact dvdG_add hdz hdcz
    have hd_2v : d ∣₉ ofInt (2 * (V : Int)) := by
      have h1 : z - conj z = ofInt (2 * (V : Int)) * iu := by
        dsimp [z, conj, ofInt, iu]; apply GInt.ext <;> simp <;> omega
      have h2 : (z - conj z) * (-iu) = ofInt (2 * (V : Int)) := by
        rw [h1]; apply GInt.ext <;> simp [iu] <;> grind
      rw [← h2]; exact dvdG_mul_right (-iu) (dvdG_sub hdz hdcz)
    have hd_2 : d ∣₉ ofInt 2 := by
      have hlin : ofInt x * ofInt (2 * (U : Int)) + ofInt y * ofInt (2 * (V : Int)) =
          ofInt 2 := by
        rw [← ofInt_mul, ← ofInt_mul, ← ofInt_add]
        apply congrArg ofInt
        calc
          x * (2 * (U : Int)) + y * (2 * (V : Int)) =
              2 * (x * (U : Int) + y * (V : Int)) := by grind
          _ = 2 * 1 := by rw [hbez]
          _ = 2 := by decide
      rw [← hlin]
      exact dvdG_add (dvdG_mul_left (ofInt x) hd_2u) (dvdG_mul_left (ofInt y) hd_2v)
    have hnd_4 : norm d ∣ 4 := by
      have := norm_dvd_of_dvdG hd_2
      rwa [norm_ofInt] at this
    have hnd_ck : norm d ∣ ((c ^ k : Nat) : Int) := by
      have := norm_dvd_of_dvdG hdz
      rwa [hnorm_z, ← nat_cast_pow] at this
    have hck_odd : (c ^ k) % 2 = 1 := nat_odd_pow hc_odd k
    have hnd_nn : 0 ≤ norm d := norm_nonneg d
    have hnd_odd : (norm d) % 2 = 1 := by
      rcases hnd_ck with ⟨q, hq⟩
      have hdiv_ck : c ^ k = 2 * ((c ^ k) / 2) + 1 := by omega
      have hck_int_odd : (((c ^ k : Nat) : Int)) % 2 = 1 := by rw [hdiv_ck]; simp
      rw [hq] at hck_int_odd
      have : (norm d * q) % 2 = ((norm d % 2) * (q % 2)) % 2 := Int.mul_emod (norm d) q 2
      by_contra hev
      have h0 : norm d % 2 = 0 := by omega
      rw [h0] at this; omega
    have hnd_le4 : norm d ≤ 4 := by
      rcases hnd_4 with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        by_contra hle
        have hq0 : q ≤ 0 := by omega
        have : norm d * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hnd_nn hq0
        omega
      by_contra hgt
      have hge5 : 5 ≤ norm d := by omega
      have : (5 : Int) * 1 ≤ norm d * q := Int.mul_le_mul hge5 hq_pos (by decide) hnd_nn
      omega
    have hnd1 : norm d = 1 := by
      by_cases h3 : norm d = 3
      · rcases hnd_4 with ⟨q, hq⟩; rw [h3] at hq; omega
      · omega
    exact (isUnitG_iff_norm_eq_one d).mpr hnd1
  have hprod : z * conj z = 1 * ((ofInt (c : Int)) ^ k) := by
    rw [one_mul, mul_conj, hnorm_z, ofInt_pow]
  obtain ⟨u1, a1, _, _, hu1, _, hz_eq, _⟩ :=
    coprimeG_mul_eq_unit_mul_pow hk1 hcop_zz ⟨1, one_mul 1⟩ hprod
  obtain ⟨v1, _, rfl⟩ := unit_is_odd_pow hu1 hk_odd
  let γ := v1 * a1
  have hz_γ : z = γ ^ k := by
    dsimp [γ]; rw [mul_pow, ← hz_eq]
  have hnorm_γ : norm γ = (c : Int) := by
    have hpow_eq : (norm γ) ^ k = (c : Int) ^ k := by
      rw [← norm_pow, ← hz_γ, hnorm_z]
    have hc_nn : (0 : Int) ≤ (c : Int) := Int.natCast_nonneg c
    exact int_pow_inj_nonneg hk1 (norm_nonneg γ) hc_nn hpow_eq
  have hcop_γ : Nat.Coprime γ.re.natAbs γ.im.natAbs := by
    apply nat_coprime_of_no_common_div
    intro d h1 h2
    have hd_γ : ofInt (d : Int) ∣₉ γ := by
      have hr : (d : Int) ∣ γ.re := Int.ofNat_dvd_left.mpr h1
      have hi : (d : Int) ∣ γ.im := Int.ofNat_dvd_left.mpr h2
      rcases hr with ⟨qr, hqr⟩
      rcases hi with ⟨qi, hqi⟩
      refine ⟨⟨qr, qi⟩, ?_⟩
      apply GInt.ext <;> simp [ofInt, hqr, hqi]
    have hdk_z : (ofInt (d : Int)) ^ k ∣₉ z := by
      rcases hd_γ with ⟨w, hw⟩
      refine ⟨w ^ k, ?_⟩
      rw [hz_γ, hw, mul_pow]
    rw [← ofInt_pow, ← nat_cast_pow] at hdk_z
    rcases hdk_z with ⟨w, hw⟩
    have hre_z : (U : Int) = ((d ^ k : Nat) : Int) * w.re := by
      have := congrArg GInt.re hw; simpa [z, ofInt] using this
    have him_z : (V : Int) = ((d ^ k : Nat) : Int) * w.im := by
      have := congrArg GInt.im hw; simpa [z, ofInt] using this
    have hdk_u : d ^ k ∣ U := Int.ofNat_dvd.mp ⟨w.re, hre_z⟩
    have hdk_v : d ^ k ∣ V := Int.ofNat_dvd.mp ⟨w.im, him_z⟩
    have hd_dk : d ∣ d ^ k := by
      cases k with
      | zero => omega
      | succ m => exact ⟨d ^ m, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hdg : d ∣ Nat.gcd U V :=
      Nat.dvd_gcd (Nat.dvd_trans hd_dk hdk_u) (Nat.dvd_trans hd_dk hdk_v)
    rw [hcop] at hdg
    exact nat_dvd_one_eq_one hdg
  have hsq_nat : γ.re.natAbs * γ.re.natAbs + γ.im.natAbs * γ.im.natAbs = c := by
    have h1 := natAbs_sq_eq γ.re
    have h2 := natAbs_sq_eq γ.im
    have hcast : ((γ.re.natAbs * γ.re.natAbs + γ.im.natAbs * γ.im.natAbs : Nat) : Int) =
        (c : Int) := by
      have hadd : ((γ.re.natAbs * γ.re.natAbs + γ.im.natAbs * γ.im.natAbs : Nat) : Int) =
          ((γ.re.natAbs * γ.re.natAbs : Nat) : Int) + ((γ.im.natAbs * γ.im.natAbs : Nat) : Int) := by
        omega
      rw [hadd, h1, h2]; exact hnorm_γ
    omega
  have hre_pos : 1 ≤ γ.re.natAbs := by
    by_contra h0
    have hz0 : γ.re.natAbs = 0 := by omega
    rw [hz0] at hcop_γ hsq_nat
    have him1 : γ.im.natAbs = 1 := by simpa [Nat.Coprime] using hcop_γ
    rw [him1] at hsq_nat; omega
  have him_pos : 1 ≤ γ.im.natAbs := by
    by_contra h0
    have hz0 : γ.im.natAbs = 0 := by omega
    rw [hz0] at hcop_γ hsq_nat
    have hre1 : γ.re.natAbs = 1 := by simpa [Nat.Coprime] using hcop_γ
    rw [hre1] at hsq_nat; omega
  have hsum_odd : (γ.re.natAbs + γ.im.natAbs) % 2 = 1 := by
    have hsq_mod : ((γ.re.natAbs + γ.im.natAbs) * (γ.re.natAbs + γ.im.natAbs)) % 2 = 1 := by
      have hid : (γ.re.natAbs + γ.im.natAbs) * (γ.re.natAbs + γ.im.natAbs) =
          c + 2 * (γ.re.natAbs * γ.im.natAbs) := by rw [← hsq_nat]; grind
      rw [hid]; omega
    rwa [nat_sq_mod2] at hsq_mod
  exact ⟨γ, hz_γ, hnorm_γ, hre_pos, him_pos, hcop_γ, hsum_odd⟩

end TeraiConjecture
