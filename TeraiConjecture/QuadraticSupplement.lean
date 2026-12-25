module

/-
  TeraiConjecture/QuadraticSupplement.lean
  - Self-contained cyclotomic `Z[ζ₈]` proof of Gauss's second quadratic supplement
    (`two_not_sq_mod_prime_3_or_5_mod8`: `+2` is a quadratic non-residue modulo every
    prime `p ≡ 3 or 5 (mod 8)`) and Fermat's Little Theorem in core Lean 4 (`Init` only).
  - Unconditional Universal Exponent and Parity Lock (`terai_parity_lock_5mod8`):
    for EVERY primitive Pythagorean triple `(a, b, c)` with `c ≡ 5 (mod 8)` (arbitrary
    numbers of prime factors `ω(b)` and `ω(c)`), every positive integer solution
    `x² + b^y = c^z` satisfies `gcd(x, b) = gcd(x, c) = 1`, `y ≡ 2 (mod 4)`, and
    `z ≡ 2 (mod 4)` (`y = 2r`, `z = 2k` with `r, k ≥ 1` both odd).
-/

public import TeraiConjecture.Basic

@[expose] public section

namespace TeraiConjecture

open GInt IntUFD

/-! ### Binomial Divisibility `p ∣ choose p k` for `1 ≤ k < p` -/

def bchoose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => bchoose n k + bchoose n (k + 1)

theorem bchoose_zero_right (n : Nat) : bchoose n 0 = 1 := by
  cases n <;> rfl

theorem bchoose_gt_zero : ∀ (n k : Nat), n < k → bchoose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    unfold bchoose
    rw [bchoose_gt_zero n k (by omega), bchoose_gt_zero n (k + 1) (by omega)]

theorem bchoose_self : ∀ n : Nat, bchoose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold bchoose
    rw [bchoose_self n, bchoose_gt_zero n (n + 1) (by omega)]

theorem bchoose_succ_absorption : ∀ (n k : Nat),
    (k + 1) * bchoose (n + 1) (k + 1) = (n + 1) * bchoose n k
  | 0, 0 => rfl
  | 0, _ + 1 => by simp [bchoose]
  | n + 1, 0 => by
    have ih := bchoose_succ_absorption n 0
    rw [bchoose_zero_right n] at ih
    have ih' : bchoose (n + 1) 1 = n + 1 := by simpa using ih
    have hexp : bchoose (n + 2) 1 = bchoose (n + 1) 0 + bchoose (n + 1) 1 := rfl
    change 1 * bchoose (n + 2) 1 = (n + 2) * bchoose (n + 1) 0
    rw [hexp, bchoose_zero_right (n + 1), ih']
    omega
  | n + 1, j + 1 => by
    have ih1 := bchoose_succ_absorption n j
    have ih2 := bchoose_succ_absorption n (j + 1)
    have hexp1 : bchoose (n + 2) (j + 2) = bchoose (n + 1) (j + 1) + bchoose (n + 1) (j + 2) := rfl
    have hexp2 : bchoose (n + 1) (j + 1) = bchoose n j + bchoose n (j + 1) := rfl
    rw [hexp1, Nat.mul_add]
    have hsplit : (j + 2) * bchoose (n + 1) (j + 1) =
        (j + 1) * bchoose (n + 1) (j + 1) + bchoose (n + 1) (j + 1) := by grind
    rw [hsplit, ih1, ih2, hexp2]
    grind

theorem prime_dvd_bchoose {p k : Nat} (hp : IsNatPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ bchoose p k := by
  cases p with
  | zero => have := hp.1; omega
  | succ p' =>
    cases k with
    | zero => omega
    | succ j =>
      have habs := bchoose_succ_absorption p' j
      have hdvd : (p' + 1) ∣ (j + 1) * bchoose (p' + 1) (j + 1) :=
        ⟨bchoose p' j, habs⟩
      have hcop : Nat.Coprime (p' + 1) (j + 1) := by
        unfold Nat.Coprime
        have hg1 : Nat.gcd (p' + 1) (j + 1) ∣ (p' + 1) := Nat.gcd_dvd_left _ _
        have hg2 : Nat.gcd (p' + 1) (j + 1) ∣ (j + 1) := Nat.gcd_dvd_right _ _
        rcases hp.2 _ hg1 with h1 | hpeq
        · exact h1
        · exfalso
          have hle : Nat.gcd (p' + 1) (j + 1) ≤ j + 1 := Nat.le_of_dvd (by omega) hg2
          omega
      exact nat_coprime_dvd_of_dvd_mul hcop hdvd

/-! ### Cyclotomic Ring `Z8 = Z[ζ₈]` (`ζ₈⁴ = -1`) and Freshman's Dream -/

structure Z8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Z8

def ofInt8 (n : Int) : Z8 := ⟨n, 0, 0, 0⟩
def zero8 : Z8 := ⟨0, 0, 0, 0⟩
def one8  : Z8 := ⟨1, 0, 0, 0⟩
def zeta8 : Z8 := ⟨0, 1, 0, 0⟩
def negZeta3 : Z8 := ⟨0, 0, 0, -1⟩
/-- `τ = ζ₈ - ζ₈³ = ζ₈ + ζ₈⁻¹`, satisfying `τ² = 2`. -/
def tau8 : Z8 := ⟨0, 1, 0, -1⟩

def add (x y : Z8) : Z8 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : Z8) : Z8 :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub (x y : Z8) : Z8 :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

def smul (k : Int) (x : Z8) : Z8 :=
  ⟨k * x.c0, k * x.c1, k * x.c2, k * x.c3⟩

def mul (x y : Z8) : Z8 :=
  ⟨x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1,
   x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩

def zpow (x : Z8) : Nat → Z8
  | 0 => one8
  | k + 1 => mul (zpow x k) x

instance : Add Z8 := ⟨add⟩
instance : Neg Z8 := ⟨neg⟩
instance : Sub Z8 := ⟨sub⟩
instance : Mul Z8 := ⟨mul⟩
instance : Pow Z8 Nat := ⟨zpow⟩

@[ext]
theorem ext {x y : Z8} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem add_c0 (x y : Z8) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem add_c1 (x y : Z8) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem add_c2 (x y : Z8) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem add_c3 (x y : Z8) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] theorem neg_c0 (x : Z8) : (-x).c0 = -x.c0 := rfl
@[simp] theorem neg_c1 (x : Z8) : (-x).c1 = -x.c1 := rfl
@[simp] theorem neg_c2 (x : Z8) : (-x).c2 = -x.c2 := rfl
@[simp] theorem neg_c3 (x : Z8) : (-x).c3 = -x.c3 := rfl
@[simp] theorem sub_c0 (x y : Z8) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem sub_c1 (x y : Z8) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem sub_c2 (x y : Z8) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem sub_c3 (x y : Z8) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] theorem smul_c0 (k : Int) (x : Z8) : (smul k x).c0 = k * x.c0 := rfl
@[simp] theorem smul_c1 (k : Int) (x : Z8) : (smul k x).c1 = k * x.c1 := rfl
@[simp] theorem smul_c2 (k : Int) (x : Z8) : (smul k x).c2 = k * x.c2 := rfl
@[simp] theorem smul_c3 (k : Int) (x : Z8) : (smul k x).c3 = k * x.c3 := rfl
@[simp] theorem mul_c0 (x y : Z8) :
    (x * y).c0 = x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1 := rfl
@[simp] theorem mul_c1 (x y : Z8) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2 := rfl
@[simp] theorem mul_c2 (x y : Z8) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3 := rfl
@[simp] theorem mul_c3 (x y : Z8) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 := rfl
@[simp] theorem pow_zero8 (x : Z8) : x ^ (0 : Nat) = one8 := rfl
@[simp] theorem pow_succ8 (x : Z8) (k : Nat) : x ^ (k + 1) = (x ^ k) * x := rfl

theorem add_comm8 (x y : Z8) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc8 (x y z : Z8) : x + y + z = x + (y + z) := by apply ext <;> simp <;> omega
theorem zero_add8 (x : Z8) : zero8 + x = x := by apply ext <;> simp [zero8]
theorem add_zero8 (x : Z8) : x + zero8 = x := by apply ext <;> simp [zero8]
theorem one_mul8 (x : Z8) : one8 * x = x := by apply ext <;> simp [one8]
theorem mul_one8 (x : Z8) : x * one8 = x := by apply ext <;> simp [one8]
theorem mul_comm8 (x y : Z8) : x * y = y * x := by apply ext <;> simp <;> grind
theorem mul_assoc8 (x y z : Z8) : x * y * z = x * (y * z) := by apply ext <;> simp <;> grind
theorem right_distrib8 (x y z : Z8) : (x + y) * z = x * z + y * z := by apply ext <;> simp <;> grind
theorem left_distrib8 (x y z : Z8) : x * (y + z) = x * y + x * z := by apply ext <;> simp <;> grind

theorem pow_add8 (x : Z8) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by simp [mul_one8]
  | n + 1 => by rw [Nat.add_succ, pow_succ8, pow_succ8, pow_add8 x m n, mul_assoc8]

theorem pow_mul8 (x : Z8) (m : Nat) : ∀ n : Nat, x ^ (m * n) = (x ^ m) ^ n
  | 0 => rfl
  | n + 1 => by rw [Nat.mul_succ, pow_add8, pow_succ8, pow_mul8 x m n]

theorem ofInt8_add (a b : Int) : ofInt8 (a + b) = ofInt8 a + ofInt8 b := by
  apply ext <;> simp [ofInt8]

theorem ofInt8_mul (a b : Int) : ofInt8 (a * b) = ofInt8 a * ofInt8 b := by
  apply ext <;> simp [ofInt8]

theorem ofInt8_pow (a : Int) : ∀ k : Nat, ofInt8 (a ^ k) = (ofInt8 a) ^ k
  | 0 => by simp [ofInt8, one8]
  | k + 1 => by rw [Int.pow_succ, ofInt8_mul, ofInt8_pow a k, pow_succ8]

def ModEq8 (m : Int) (x y : Z8) : Prop :=
  (m ∣ x.c0 - y.c0) ∧ (m ∣ x.c1 - y.c1) ∧ (m ∣ x.c2 - y.c2) ∧ (m ∣ x.c3 - y.c3)

theorem modEq8_refl (m : Int) (x : Z8) : ModEq8 m x x := by
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> omega

theorem modEq8_trans {m : Int} {x y z : Z8} (h1 : ModEq8 m x y) (h2 : ModEq8 m y z) :
    ModEq8 m x z := by
  rcases h1 with ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩⟩
  rcases h2 with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩, ⟨b3, hb3⟩⟩
  refine ⟨⟨a0 + b0, ?_⟩, ⟨a1 + b1, ?_⟩, ⟨a2 + b2, ?_⟩, ⟨a3 + b3, ?_⟩⟩ <;> grind

theorem modEq8_add {m : Int} {x1 y1 x2 y2 : Z8}
    (h1 : ModEq8 m x1 y1) (h2 : ModEq8 m x2 y2) : ModEq8 m (x1 + x2) (y1 + y2) := by
  rcases h1 with ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩⟩
  rcases h2 with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩, ⟨b3, hb3⟩⟩
  refine ⟨⟨a0 + b0, ?_⟩, ⟨a1 + b1, ?_⟩, ⟨a2 + b2, ?_⟩, ⟨a3 + b3, ?_⟩⟩ <;> simp <;> grind

theorem modEq8_mul_left {m : Int} (z : Z8) {x y : Z8} (h : ModEq8 m x y) :
    ModEq8 m (z * x) (z * y) := by
  rcases h with ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩⟩
  have e0 : x.c0 = y.c0 + m * a0 := by omega
  have e1 : x.c1 = y.c1 + m * a1 := by omega
  have e2 : x.c2 = y.c2 + m * a2 := by omega
  have e3 : x.c3 = y.c3 + m * a3 := by omega
  refine ⟨⟨z.c0 * a0 - z.c1 * a3 - z.c2 * a2 - z.c3 * a1, ?_⟩,
          ⟨z.c0 * a1 + z.c1 * a0 - z.c2 * a3 - z.c3 * a2, ?_⟩,
          ⟨z.c0 * a2 + z.c1 * a1 + z.c2 * a0 - z.c3 * a3, ?_⟩,
          ⟨z.c0 * a3 + z.c1 * a2 + z.c2 * a1 + z.c3 * a0, ?_⟩⟩ <;>
    simp [e0, e1, e2, e3] <;> grind

/-- Partial binomial expansion `∑_{j=0}^{k} C(n, j) x^j y^{n - j}` in `Z8`. -/
def binomPart (x y : Z8) (n : Nat) : Nat → Z8
  | 0 => smul (bchoose n 0 : Int) (y ^ n)
  | k + 1 => binomPart x y n k + smul (bchoose n (k + 1) : Int) ((x ^ (k + 1)) * (y ^ (n - (k + 1))))

/-- Shifted partial sum `∑_{j=0}^{k} C(n, j) x^{j+1} y^{n - j}` = `binomPart * x`. -/
theorem binomPart_mul_x (x y : Z8) (n : Nat) : ∀ k : Nat,
    binomPart x y n k * x =
      match k with
      | 0 => smul (bchoose n 0 : Int) (x * (y ^ n))
      | j + 1 => (binomPart x y n j * x) +
          smul (bchoose n (j + 1) : Int) ((x ^ (j + 2)) * (y ^ (n - (j + 1))))
  | 0 => by
    dsimp [binomPart]
    apply ext <;> simp <;> grind
  | j + 1 => by
    have hexp : binomPart x y n (j + 1) =
        binomPart x y n j + smul (bchoose n (j + 1) : Int) ((x ^ (j + 1)) * (y ^ (n - (j + 1)))) := rfl
    rw [hexp, right_distrib8]
    have hterm : smul (bchoose n (j + 1) : Int) ((x ^ (j + 1)) * (y ^ (n - (j + 1)))) * x =
        smul (bchoose n (j + 1) : Int) ((x ^ (j + 2)) * (y ^ (n - (j + 1)))) := by
      have hp : x ^ (j + 2) = (x ^ (j + 1)) * x := rfl
      rw [hp]
      apply ext <;> simp <;> grind
    rw [hterm]

theorem binomPart_mul_y (x y : Z8) (n : Nat) : ∀ k : Nat, k ≤ n →
    binomPart x y n k * y =
      (if k = 0 then smul (bchoose n 0 : Int) (y ^ (n + 1))
       else binomPart x y n (k - 1) * y +
            smul (bchoose n k : Int) ((x ^ k) * (y ^ (n + 1 - k))))
  | 0, _ => by
    dsimp [binomPart]
    apply ext <;> simp <;> grind
  | j + 1, hle => by
    have hexp : binomPart x y n (j + 1) =
        binomPart x y n j + smul (bchoose n (j + 1) : Int) ((x ^ (j + 1)) * (y ^ (n - (j + 1)))) := rfl
    rw [hexp, right_distrib8]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
    rw [hsub]
    have hterm : smul (bchoose n (j + 1) : Int) ((x ^ (j + 1)) * (y ^ (n - (j + 1)))) * y =
        smul (bchoose n (j + 1) : Int) ((x ^ (j + 1)) * (y ^ ((n - (j + 1)) + 1))) := by
      have hp : y ^ ((n - (j + 1)) + 1) = (y ^ (n - (j + 1))) * y := rfl
      rw [hp]; apply ext <;> simp <;> grind
    rw [hterm]

/-- Combine `binomPart x y n k * y + binomPart x y n (k - 1) * x` into `binomPart x y (n + 1) k`. -/
theorem binom_pascal_step (x y : Z8) (n : Nat) : ∀ k : Nat, k ≤ n →
    binomPart x y (n + 1) k =
      (binomPart x y n k * y) +
      (match k with
       | 0 => zero8
       | j + 1 => binomPart x y n j * x)
  | 0, _ => by
    dsimp [binomPart]
    rw [bchoose_zero_right, bchoose_zero_right, add_zero8]
    apply ext <;> simp <;> grind
  | j + 1, hle => by
    have ih := binom_pascal_step x y n j (by omega)
    have hexp_n1 : binomPart x y (n + 1) (j + 1) =
        binomPart x y (n + 1) j +
        smul (bchoose (n + 1) (j + 1) : Int) ((x ^ (j + 1)) * (y ^ (n + 1 - (j + 1)))) := rfl
    rw [hexp_n1, ih]
    have hexp_y : binomPart x y n (j + 1) * y =
        (binomPart x y n j * y) +
        smul (bchoose n (j + 1) : Int) ((x ^ (j + 1)) * (y ^ (n + 1 - (j + 1)))) := by
      have hy := binomPart_mul_y x y n (j + 1) hle
      simpa using hy
    rw [hexp_y]
    cases j with
    | zero =>
      dsimp only
      rw [add_zero8, binomPart_mul_x x y n 0]
      dsimp only
      have hb : bchoose (n + 1) 1 = bchoose n 0 + bchoose n 1 := rfl
      have hcast : ((bchoose (n + 1) 1 : Nat) : Int) =
          (bchoose n 0 : Int) + (bchoose n 1 : Int) := by rw [hb]; omega
      have hsub : n + 1 - 1 = n := by omega
      have hx1 : x ^ (1 : Nat) = x := one_mul8 x
      rw [hcast, hsub, hx1]
      apply ext <;> simp <;> grind
    | succ r =>
      dsimp only
      have hx_step := binomPart_mul_x x y n (r + 1)
      dsimp only at hx_step
      rw [hx_step]
      have hb : bchoose (n + 1) (r + 2) = bchoose n (r + 1) + bchoose n (r + 2) := rfl
      have hcast : ((bchoose (n + 1) (r + 2) : Nat) : Int) =
          (bchoose n (r + 1) : Int) + (bchoose n (r + 2) : Int) := by rw [hb]; omega
      have hsub : n + 1 - (r + 2) = n - (r + 1) := by omega
      rw [hcast, hsub]
      apply ext <;> simp <;> grind

theorem binom_theorem8 (x y : Z8) : ∀ n : Nat, (x + y) ^ n = binomPart x y n n
  | 0 => by
    dsimp [binomPart]
    apply ext <;> simp [bchoose, one8]
  | n + 1 => by
    rw [pow_succ8, binom_theorem8 x y n, mul_comm8 _ (x + y), right_distrib8,
        mul_comm8 x _, mul_comm8 y _]
    have hexp : binomPart x y (n + 1) (n + 1) =
        binomPart x y (n + 1) n +
        smul (bchoose (n + 1) (n + 1) : Int) ((x ^ (n + 1)) * (y ^ (n + 1 - (n + 1)))) := rfl
    rw [hexp, binom_pascal_step x y n n (Nat.le_refl n)]
    cases n with
    | zero =>
      dsimp [binomPart, bchoose]
      apply ext <;> simp [zero8, one8] <;> grind
    | succ m =>
      dsimp only
      have hx_step := binomPart_mul_x x y (m + 1) (m + 1)
      dsimp only at hx_step
      rw [hx_step, bchoose_self (m + 2), bchoose_self (m + 1), Nat.sub_self,
          pow_zero8, mul_one8]
      apply ext <;> simp [one8] <;> omega

theorem binomPart_middle_zero_mod_prime {p : Nat} (hp : IsNatPrime p) (x y : Z8) :
    ∀ k : Nat, k < p → ModEq8 (p : Int) (binomPart x y p k) (y ^ p)
  | 0, _ => by
    dsimp [binomPart]
    rw [bchoose_zero_right]
    have h1 : smul ((1 : Nat) : Int) (y ^ p) = y ^ p := by apply ext <;> simp
    rw [h1]; exact modEq8_refl (p : Int) (y ^ p)
  | j + 1, hlt => by
    have ih := binomPart_middle_zero_mod_prime hp x y j (by omega)
    have hexp : binomPart x y p (j + 1) =
        binomPart x y p j + smul (bchoose p (j + 1) : Int) ((x ^ (j + 1)) * (y ^ (p - (j + 1)))) := rfl
    rw [hexp]
    have hdvd : p ∣ bchoose p (j + 1) := prime_dvd_bchoose hp (by omega) hlt
    rcases hdvd with ⟨q, hq⟩
    have hcast : ((bchoose p (j + 1) : Nat) : Int) = (p : Int) * (q : Int) := by
      rw [hq]; simp
    let term := smul (bchoose p (j + 1) : Int) ((x ^ (j + 1)) * (y ^ (p - (j + 1))))
    have hterm0 : ModEq8 (p : Int) term zero8 := by
      dsimp [term]
      rw [hcast]
      let w := (x ^ (j + 1)) * (y ^ (p - (j + 1)))
      refine ⟨⟨(q : Int) * w.c0, ?_⟩, ⟨(q : Int) * w.c1, ?_⟩,
              ⟨(q : Int) * w.c2, ?_⟩, ⟨(q : Int) * w.c3, ?_⟩⟩ <;>
        simp [zero8, w] <;> grind
    have hsum := modEq8_add ih hterm0
    rwa [add_zero8] at hsum

/-- Freshman's Dream in `Z[ζ₈]` modulo any prime `p`: `(x + y)^p ≡ x^p + y^p (mod p)`. -/
theorem freshman_dream8 {p : Nat} (hp : IsNatPrime p) (x y : Z8) :
    ModEq8 (p : Int) ((x + y) ^ p) ((x ^ p) + (y ^ p)) := by
  rw [binom_theorem8 x y p]
  cases p with
  | zero => have := hp.1; omega
  | succ m =>
    have hexp : binomPart x y (m + 1) (m + 1) =
        binomPart x y (m + 1) m +
        smul (bchoose (m + 1) (m + 1) : Int) ((x ^ (m + 1)) * (y ^ (m + 1 - (m + 1)))) := rfl
    rw [hexp, bchoose_self (m + 1), Nat.sub_self, pow_zero8, mul_one8]
    have h1 : smul ((1 : Nat) : Int) (x ^ (m + 1)) = x ^ (m + 1) := by apply ext <;> simp
    rw [h1]
    have hmid := binomPart_middle_zero_mod_prime hp x y m (by omega)
    have hsum := modEq8_add hmid (modEq8_refl ((m + 1 : Nat) : Int) (x ^ (m + 1)))
    rw [add_comm8 (y ^ (m + 1)) (x ^ (m + 1))] at hsum
    exact hsum

theorem zeta8_pow8 : zeta8 ^ (8 : Nat) = one8 := by decide
theorem negZeta3_pow8 : negZeta3 ^ (8 : Nat) = one8 := by decide
theorem tau8_sq : tau8 ^ (2 : Nat) = ofInt8 2 := by decide

theorem tau8_frob_3_or_5_mod8 {p : Nat} (hp : IsNatPrime p)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) :
    ModEq8 (p : Int) (tau8 ^ p) (-tau8) := by
  have hsplit : tau8 = zeta8 + negZeta3 := by decide
  conv => lhs; rw [hsplit]
  have hfd := freshman_dream8 hp zeta8 negZeta3
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  have hz : zeta8 ^ p = zeta8 ^ (p % 8) := by
    conv => lhs; rw [hdiv]
    rw [pow_add8, pow_mul8, zeta8_pow8]
    have h1pow : ∀ k : Nat, one8 ^ k = one8 := by
      intro k; induction k with | zero => rfl | succ r ih => rw [pow_succ8, ih, mul_one8]
    rw [h1pow, one_mul8]
  have hnz : negZeta3 ^ p = negZeta3 ^ (p % 8) := by
    conv => lhs; rw [hdiv]
    rw [pow_add8, pow_mul8, negZeta3_pow8]
    have h1pow : ∀ k : Nat, one8 ^ k = one8 := by
      intro k; induction k with | zero => rfl | succ r ih => rw [pow_succ8, ih, mul_one8]
    rw [h1pow, one_mul8]
  rw [hz, hnz] at hfd
  rcases hmod with h3 | h5
  · rw [h3] at hfd
    have hs3 : (zeta8 ^ (3 : Nat)) + (negZeta3 ^ (3 : Nat)) = -tau8 := by decide
    rwa [hs3] at hfd
  · rw [h5] at hfd
    have hs5 : (zeta8 ^ (5 : Nat)) + (negZeta3 ^ (5 : Nat)) = -tau8 := by decide
    rwa [hs5] at hfd

end Z8

open Z8

/-! ### Fermat's Little Theorem and Gauss's Second Supplement for `2` -/

theorem fermat_little_nat {p : Nat} (hp : IsNatPrime p) :
    ∀ a : Nat, (p : Int) ∣ ((a : Int) ^ p - (a : Int))
  | 0 => by
    cases p with
    | zero => have := hp.1; omega
    | succ m =>
      have h0 : ((0 : Nat) : Int) ^ (m + 1) = 0 := by rw [Int.pow_succ]; simp
      rw [h0]; exact ⟨0, by simp⟩
  | a + 1 => by
    have ih := fermat_little_nat hp a
    have hfd := (freshman_dream8 hp (ofInt8 (a : Int)) (ofInt8 1)).1
    rw [← ofInt8_add, ← ofInt8_pow, ← ofInt8_pow, ← ofInt8_pow, ← ofInt8_add] at hfd
    dsimp [ofInt8] at hfd
    have h1p : ∀ k : Nat, (1 : Int) ^ k = 1 := by
      intro k; induction k with | zero => simp | succ m ihm => rw [Int.pow_succ, ihm]; rfl
    rw [h1p p] at hfd
    have hcast : ((a + 1 : Nat) : Int) = (a : Int) + 1 := by omega
    rw [hcast]
    rcases hfd with ⟨k1, hk1⟩
    rcases ih with ⟨k2, hk2⟩
    refine ⟨k1 + k2, ?_⟩
    grind

theorem fermat_little_int {p : Nat} (hp : IsNatPrime p) (hp_odd : p % 2 = 1) (x : Int) :
    (p : Int) ∣ (x ^ p - x) := by
  by_cases hx : 0 ≤ x
  · have hnat : x = (x.toNat : Int) := (Int.toNat_of_nonneg hx).symm
    rw [hnat]
    exact fermat_little_nat hp x.toNat
  · have hnx : 0 ≤ -x := by omega
    have hnat : -x = ((-x).toNat : Int) := (Int.toNat_of_nonneg hnx).symm
    have hpos := fermat_little_nat hp (-x).toNat
    rw [← hnat] at hpos
    have hneg_pow : ∀ k : Nat, (-x) ^ (2 * k) = x ^ (2 * k) := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hstep, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]
        grind
    have hp_eq : p = 2 * (p / 2) + 1 := by omega
    have hodd_pow : (-x) ^ p = -(x ^ p) := by
      conv => lhs; rw [hp_eq]
      conv => rhs; rw [hp_eq]
      rw [Int.pow_succ, hneg_pow (p / 2), Int.pow_succ]
      grind
    rw [hodd_pow] at hpos
    rcases hpos with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    grind

theorem int_prime_dvd_mul {p : Nat} (hp : IsNatPrime p) {a b : Int}
    (hd : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ (a * b).natAbs := by
    rcases hd with ⟨q, hq⟩
    have h1 := congrArg Int.natAbs hq
    rw [Int.natAbs_mul (p : Int) q] at h1
    have hp_abs : ((p : Int)).natAbs = p := rfl
    rw [hp_abs] at h1
    exact ⟨q.natAbs, h1⟩
  rw [Int.natAbs_mul] at hnat
  rcases nat_prime_dvd_mul hp hnat with ha | hb
  · left
    rcases Int.natAbs_eq a with h1 | h1
    · rw [h1]; exact Int.ofNat_dvd.mpr ha
    · rw [h1]
      rcases Int.ofNat_dvd.mpr ha with ⟨q, hq⟩
      exact ⟨-q, by grind⟩
  · right
    rcases Int.natAbs_eq b with h1 | h1
    · rw [h1]; exact Int.ofNat_dvd.mpr hb
    · rw [h1]
      rcases Int.ofNat_dvd.mpr hb with ⟨q, hq⟩
      exact ⟨-q, by grind⟩

theorem fermat_pow_pred_mod_prime {p : Nat} (hp : IsNatPrime p) (hp_odd : p % 2 = 1)
    {x : Int} (hnot : ¬((p : Int) ∣ x)) :
    (p : Int) ∣ (x ^ (p - 1) - 1) := by
  have hflt := fermat_little_int hp hp_odd x
  have hfac : x ^ p - x = x * (x ^ (p - 1) - 1) := by
    cases p with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Int.pow_succ]
      grind
  rw [hfac] at hflt
  rcases int_prime_dvd_mul hp hflt with hx | h1
  · exact absurd hx hnot
  · exact h1

/-- Euler criterion at `2` for primes `p ≡ 3 or 5 (mod 8)`: `p ∣ (2^{(p+1)/2} + 2)`. -/
theorem euler_two_3_or_5_mod8 {p : Nat} (hp : IsNatPrime p)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) :
    (p : Int) ∣ ((2 : Int) ^ ((p + 1) / 2) + 2) := by
  have hfrob := tau8_frob_3_or_5_mod8 hp hmod
  have hmul := modEq8_mul_left tau8 hfrob
  have htau_p1 : tau8 * (tau8 ^ p) = ofInt8 ((2 : Int) ^ ((p + 1) / 2)) := by
    have hcomm : tau8 * (tau8 ^ p) = tau8 ^ (p + 1) := by
      rw [mul_comm8]; rfl
    rw [hcomm]
    have hp1_even : p + 1 = 2 * ((p + 1) / 2) := by
      rcases hmod with h3 | h5 <;> omega
    conv => lhs; rw [hp1_even]
    rw [pow_mul8, tau8_sq, ← ofInt8_pow]
  have hrhs : tau8 * (-tau8) = ofInt8 (-2) := by decide
  rw [htau_p1, hrhs] at hmul
  have hc0 := hmul.1
  dsimp [ofInt8] at hc0
  rcases hc0 with ⟨q, hq⟩
  exact ⟨q, by omega⟩

/-- **Gauss's Second Supplement for `2`**: for every prime `p ≡ 3 or 5 (mod 8)`,
    `x² ≡ 2 w² (mod p)` forces `p ∣ x` and `p ∣ w`. -/
theorem two_not_sq_mod_prime_3_or_5_mod8 {p : Nat} (hp : IsNatPrime p)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) {x w : Int}
    (hdvd : (p : Int) ∣ (x * x - 2 * (w * w))) :
    ((p : Int) ∣ x) ∧ ((p : Int) ∣ w) := by
  have hp_odd : p % 2 = 1 := by rcases hmod with h3 | h5 <;> omega
  have hp3 : 3 ≤ p := by rcases hmod with h3 | h5 <;> omega
  by_cases hw : (p : Int) ∣ w
  · have hx2 : (p : Int) ∣ x * x := by
      rcases hdvd with ⟨q1, hq1⟩
      rcases hw with ⟨q2, hq2⟩
      refine ⟨q1 + 2 * q2 * w, ?_⟩
      rw [hq2] at hq1 ⊢; grind
    rcases int_prime_dvd_mul hp hx2 with hx | hx
    · exact ⟨hx, hw⟩
    · exact ⟨hx, hw⟩
  · exfalso
    have hx_not : ¬((p : Int) ∣ x) := by
      intro hx
      have h2w2 : (p : Int) ∣ 2 * (w * w) := by
        rcases hdvd with ⟨q1, hq1⟩
        rcases hx with ⟨q2, hq2⟩
        refine ⟨q2 * x - q1, ?_⟩
        rw [hq2] at hq1; grind
      rcases int_prime_dvd_mul hp h2w2 with h2 | hw2
      · rcases h2 with ⟨q, hq⟩
        have hq_pos : 1 ≤ q := by
          by_contra hle
          have hq0 : q ≤ 0 := by omega
          have : (p : Int) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
          omega
        have : (3 : Int) * 1 ≤ (p : Int) * q :=
          Int.mul_le_mul (by omega) hq_pos (by decide) (by omega)
        omega
      · rcases int_prime_dvd_mul hp hw2 with hw1 | hw1 <;> exact hw hw1
    let m := (p - 1) / 2
    have hm_eq : p - 1 = 2 * m := by dsimp [m]; omega
    have hm1_eq : (p + 1) / 2 = m + 1 := by dsimp [m]; omega
    have hpow_dvd : ∀ (A B : Int) (k : Nat), (p : Int) ∣ (A - B) → (p : Int) ∣ (A ^ k - B ^ k) := by
      intro A B k hAB
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ r ih =>
        rw [Int.pow_succ, Int.pow_succ]
        rcases hAB with ⟨q1, hq1⟩
        rcases ih with ⟨q2, hq2⟩
        refine ⟨A ^ r * q1 + q2 * B, ?_⟩
        grind
    have hcong1 : (p : Int) ∣ ((x * x) ^ m - (2 * (w * w)) ^ m) :=
      hpow_dvd (x * x) (2 * (w * w)) m hdvd
    have hxx_pow : ∀ k : Nat, (x * x) ^ k = x ^ (2 * k) := by
      intro k
      induction k with
      | zero => simp
      | succ r ih =>
        have hstep : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [Int.pow_succ, ih, hstep, Int.pow_succ, Int.pow_succ]
        grind
    have h2ww_pow : ∀ k : Nat, (2 * (w * w)) ^ k = ((2 : Int) ^ k) * (w ^ (2 * k)) := by
      intro k
      induction k with
      | zero => simp
      | succ r ih =>
        have hstep : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [Int.pow_succ, ih, Int.pow_succ (2 : Int) r, hstep, Int.pow_succ w, Int.pow_succ w]
        grind
    rw [hxx_pow m, h2ww_pow m, ← hm_eq] at hcong1
    have h2_cong : (p : Int) ∣ (2 * (x ^ (p - 1)) - ((2 : Int) ^ (m + 1)) * (w ^ (p - 1))) := by
      rcases hcong1 with ⟨q, hq⟩
      refine ⟨2 * q, ?_⟩
      rw [Int.pow_succ (2 : Int) m]
      grind
    have hx_flt := fermat_pow_pred_mod_prime hp hp_odd hx_not
    have hw_flt := fermat_pow_pred_mod_prime hp hp_odd hw
    have heuler := euler_two_3_or_5_mod8 hp hmod
    rw [hm1_eq] at heuler
    rcases h2_cong with ⟨q1, hq1⟩
    rcases hx_flt with ⟨q2, hq2⟩
    rcases hw_flt with ⟨q3, hq3⟩
    rcases heuler with ⟨q4, hq4⟩
    have hp_dvd_4 : (p : Int) ∣ 4 := by
      refine ⟨q1 - 2 * q2 + ((2 : Int) ^ (m + 1)) * q3 + q4, ?_⟩
      grind
    rcases hp_dvd_4 with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      by_contra hle
      have hq0 : q ≤ 0 := by omega
      have : (p : Int) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
      omega
    by_cases hq1_eq : q = 1
    · subst hq1_eq; omega
    · have : (3 : Int) * 2 ≤ (p : Int) * q :=
        Int.mul_le_mul (by omega) (by omega : 2 ≤ q) (by decide) (by omega)
      omega

/-! ### Existence of Prime Divisors `≡ 3 or 5 (mod 8)` and `≡ 5 (mod 8)` -/

/-- Every integer `b ≥ 1` congruent to `3` or `5 (mod 8)` has at least one prime
    divisor `q ∣ b` congruent to `3` or `5 (mod 8)` (since `{1, 7} mod 8` is closed
    under multiplication). -/
theorem exists_prime_dvd_3_or_5_mod8 {b : Nat} (hmod : b % 8 = 3 ∨ b % 8 = 5) :
    ∃ q : Nat, IsNatPrime q ∧ q ∣ b ∧ (q % 8 = 3 ∨ q % 8 = 5) := by
  have wf : ∀ n : Nat, n % 8 = 3 ∨ n % 8 = 5 →
      ∃ q : Nat, IsNatPrime q ∧ q ∣ n ∧ (q % 8 = 3 ∨ q % 8 = 5) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn_mod
      have hn2 : 2 ≤ n := by rcases hn_mod with h | h <;> omega
      obtain ⟨p, hp, k, rfl⟩ := exists_nat_prime_dvd hn2
      have hp_odd : p % 2 = 1 := by
        have hn_odd : (p * k) % 2 = 1 := by rcases hn_mod with h | h <;> omega
        rw [Nat.mul_mod] at hn_odd
        by_contra hev
        have h0 : p % 2 = 0 := by omega
        rw [h0] at hn_odd; omega
      have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      rcases hp8 with h1 | h3 | h5 | h7
      · have hk_lt : k < p * k := by
          have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun hz => by
            rw [hz, Nat.mul_zero] at hn2; omega)
          have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by have := hp.1; omega) hk_pos
          omega
        have hk_mod : k % 8 = 3 ∨ k % 8 = 5 := by
          have hmul : (p * k) % 8 = ((p % 8) * (k % 8)) % 8 := Nat.mul_mod p k 8
          rw [h1] at hmul
          rcases hn_mod with h | h <;> omega
        obtain ⟨q, hq, hqk, hq_mod⟩ := ih k hk_lt hk_mod
        exact ⟨q, hq, Nat.dvd_trans hqk ⟨p, Nat.mul_comm p k⟩, hq_mod⟩
      · exact ⟨p, hp, ⟨k, rfl⟩, .inl h3⟩
      · exact ⟨p, hp, ⟨k, rfl⟩, .inr h5⟩
      · have hk_lt : k < p * k := by
          have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun hz => by
            rw [hz, Nat.mul_zero] at hn2; omega)
          have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by have := hp.1; omega) hk_pos
          omega
        have hk_mod : k % 8 = 3 ∨ k % 8 = 5 := by
          have hmul : (p * k) % 8 = ((p % 8) * (k % 8)) % 8 := Nat.mul_mod p k 8
          rw [h7] at hmul
          have hk_lt8 : k % 8 < 8 := Nat.mod_lt k (by decide)
          rcases hn_mod with h | h <;> omega
        obtain ⟨q, hq, hqk, hq_mod⟩ := ih k hk_lt hk_mod
        exact ⟨q, hq, Nat.dvd_trans hqk ⟨p, Nat.mul_comm p k⟩, hq_mod⟩
  exact wf b hmod

/-- Every odd prime `p` dividing a primitive sum of two squares `m² + n²` (`gcd(m, n) = 1`)
    satisfies `p ≡ 1 (mod 4)` (Euler's first supplement `(-1 / p) = +1`). -/
theorem prime_dvd_prim_sum_sq_mod4 {p m n : Nat}
    (hp : IsNatPrime p) (hp_odd : p % 2 = 1) (hcop : Nat.Coprime m n)
    (hdvd : p ∣ (m * m + n * n)) : p % 4 = 1 := by
  by_contra hne1
  have hp4 : p % 4 = 3 := by omega
  have hnot_m : ¬((p : Int) ∣ (m : Int)) := by
    intro hm
    have hm_nat : p ∣ m := Int.ofNat_dvd.mp hm
    have hn2 : p ∣ n * n := by
      have hsub : n * n = (m * m + n * n) - m * m := by omega
      rw [hsub]; exact Nat.dvd_sub hdvd (Nat.dvd_mul_right_of_dvd hm_nat m)
    have hn_nat : p ∣ n := by rcases nat_prime_dvd_mul hp hn2 with h | h <;> exact h
    have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hm_nat hn_nat
    rw [hcop] at hpg
    have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  have hnot_n : ¬((p : Int) ∣ (n : Int)) := by
    intro hn
    have hn_nat : p ∣ n := Int.ofNat_dvd.mp hn
    have hm2 : p ∣ m * m := by
      have hsub : m * m = (m * m + n * n) - n * n := by omega
      rw [hsub]; exact Nat.dvd_sub hdvd (Nat.dvd_mul_right_of_dvd hn_nat n)
    have hm_nat : p ∣ m := by rcases nat_prime_dvd_mul hp hm2 with h | h <;> exact h
    have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hm_nat hn_nat
    rw [hcop] at hpg
    have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  let e := (p - 1) / 2
  have he_odd : e % 2 = 1 := by dsimp [e]; omega
  have he_eq : p - 1 = 2 * e := by dsimp [e]; omega
  have hdvd_int : (p : Int) ∣ ((m : Int) * (m : Int) - (-((n : Int) * (n : Int)))) := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(k : Int), ?_⟩
    have : (m : Int) * (m : Int) - (-((n : Int) * (n : Int))) = ((m * m + n * n : Nat) : Int) := by
      simp
    rw [this, hk]; simp
  have hpow_dvd : ∀ (A B : Int) (k : Nat), (p : Int) ∣ (A - B) → (p : Int) ∣ (A ^ k - B ^ k) := by
    intro A B k hAB
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ r ih =>
      rw [Int.pow_succ, Int.pow_succ]
      rcases hAB with ⟨q1, hq1⟩
      rcases ih with ⟨q2, hq2⟩
      exact ⟨A ^ r * q1 + q2 * B, by grind⟩
  have hcong := hpow_dvd ((m : Int) * (m : Int)) (-((n : Int) * (n : Int))) e hdvd_int
  have hsq_pow : ∀ (x : Int) (k : Nat), (x * x) ^ k = x ^ (2 * k) := by
    intro x k
    induction k with
    | zero => simp
    | succ r ih =>
      have hstep : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [Int.pow_succ, ih, hstep, Int.pow_succ, Int.pow_succ]; grind
  have hneg_odd_pow : ∀ (y : Int) (k : Nat), (-y) ^ (2 * k + 1) = -(y ^ (2 * k + 1)) := by
    intro y k
    induction k with
    | zero => simp [Int.pow_succ]
    | succ r ih =>
      have hstep : 2 * (r + 1) + 1 = ((2 * r + 1) + 1) + 1 := by omega
      rw [hstep, Int.pow_succ, Int.pow_succ, ih]; grind
  have he_div : e = 2 * (e / 2) + 1 := by omega
  have hrhs_pow : (-((n : Int) * (n : Int))) ^ e = -((n : Int) ^ (p - 1)) := by
    conv => lhs; rw [he_div]
    rw [hneg_odd_pow, ← he_div, hsq_pow, ← he_eq]
  rw [hsq_pow, ← he_eq, hrhs_pow] at hcong
  have hm_flt := fermat_pow_pred_mod_prime hp hp_odd hnot_m
  have hn_flt := fermat_pow_pred_mod_prime hp hp_odd hnot_n
  rcases hcong with ⟨q1, hq1⟩
  rcases hm_flt with ⟨q2, hq2⟩
  rcases hn_flt with ⟨q3, hq3⟩
  have hp_dvd_2 : (p : Int) ∣ 2 := by
    refine ⟨q1 - q2 - q3, ?_⟩
    grind
  rcases hp_dvd_2 with ⟨q, hq⟩
  have hp3 : 3 ≤ p := by omega
  have hq_pos : 1 ≤ q := by
    by_contra hle
    have hq0 : q ≤ 0 := by omega
    have : (p : Int) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
    omega
  have : (3 : Int) * 1 ≤ (p : Int) * q :=
    Int.mul_le_mul (by omega) hq_pos (by decide) (by omega)
  omega

/-- Every primitive hypotenuse `c = m² + n² ≡ 5 (mod 8)` (`gcd(m, n) = 1`) has at least
    one prime divisor `p ∣ c` with `p ≡ 5 (mod 8)` (since every prime divisor is `1 (mod 4)`,
    i.e., `1` or `5 (mod 8)`, and `{1 mod 8}` is closed under multiplication). -/
theorem exists_prime_dvd_5_mod8_of_hypotenuse {m n c : Nat}
    (hcop : Nat.Coprime m n) (hc_eq : c = m * m + n * n) (hc_mod : c % 8 = 5) :
    ∃ p : Nat, IsNatPrime p ∧ p ∣ c ∧ p % 8 = 5 := by
  have hall_1mod4 : ∀ p : Nat, IsNatPrime p → p ∣ c → p % 8 = 1 ∨ p % 8 = 5 := by
    intro p hp hpc
    have hp_odd : p % 2 = 1 := by
      have hc_odd : c % 2 = 1 := by omega
      rcases hpc with ⟨k, hk⟩
      rw [hk, Nat.mul_mod] at hc_odd
      by_contra hev
      have h0 : p % 2 = 0 := by omega
      rw [h0] at hc_odd; omega
    have hp4 : p % 4 = 1 := prime_dvd_prim_sum_sq_mod4 hp hp_odd hcop (hc_eq ▸ hpc)
    omega
  have wf : ∀ d : Nat, d ∣ c → d % 8 = 5 →
      ∃ p : Nat, IsNatPrime p ∧ p ∣ d ∧ p % 8 = 5 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hdc hd_mod
      have hd2 : 2 ≤ d := by omega
      obtain ⟨p, hp, k, rfl⟩ := exists_nat_prime_dvd hd2
      have hpc : p ∣ c := Nat.dvd_trans ⟨k, rfl⟩ hdc
      rcases hall_1mod4 p hp hpc with h1 | h5
      · have hk_lt : k < p * k := by
          have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun hz => by
            rw [hz, Nat.mul_zero] at hd2; omega)
          have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by have := hp.1; omega) hk_pos
          omega
        have hk_mod : k % 8 = 5 := by
          have hmul : (p * k) % 8 = ((p % 8) * (k % 8)) % 8 := Nat.mul_mod p k 8
          rw [h1] at hmul; omega
        obtain ⟨q, hq, hqk, hq5⟩ := ih k hk_lt (Nat.dvd_trans ⟨p, Nat.mul_comm p k⟩ hdc) hk_mod
        exact ⟨q, hq, Nat.dvd_trans hqk ⟨p, Nat.mul_comm p k⟩, hq5⟩
      · exact ⟨p, hp, ⟨k, rfl⟩, h5⟩
  exact wf c (Nat.dvd_refl c) hc_mod

/-! ### Theorem 2.1: Unconditional Universal Exponent and Parity Lock for `c ≡ 5 (mod 8)` -/

/-- For any primitive Pythagorean triple `(a, b, c)` with `c ≡ 5 (mod 8)`, the odd leg
    satisfies `b ≡ 3 (mod 8)` or `b ≡ 5 (mod 8)`. -/
theorem ppt_b_mod8_of_c_5mod8 {a b c : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5) :
    b % 8 = 3 ∨ b % 8 = 5 := by
  obtain ⟨_, _, _, _, m, n, _, hnm, _, _, _, hb_mn, hc_mn⟩ :=
    primitive_pythagorean_param hppt
  have hsq8 : ∀ x : Nat, (x * x) % 8 = 0 ∨ (x * x) % 8 = 1 ∨ (x * x) % 8 = 4 := by
    intro x
    rw [Nat.mul_mod]
    have hx : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
              x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
    rcases hx with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hc_mod : (((m * m) % 8) + ((n * n) % 8)) % 8 = 5 := by
    rw [← Nat.add_mod, ← hc_mn, hc5]
  have hb_add : b + n * n = m * m := by
    have : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hb_mod : ((b % 8) + ((n * n) % 8)) % 8 = (m * m) % 8 := by
    rw [← Nat.add_mod, hb_add]
  have hm_sq8 := hsq8 m
  have hn_sq8 := hsq8 n
  have hb8 : b % 8 < 8 := Nat.mod_lt b (by decide)
  rcases hm_sq8 with hm0 | hm1 | hm4 <;> rcases hn_sq8 with hn0 | hn1 | hn4 <;> omega

/-- **Theorem 2.1 (Unconditional Universal Exponent & Parity Lock for `c ≡ 5 (mod 8)`)**:
    Let `(a, b, c)` be *any* primitive Pythagorean triple (`ω(b)` and `ω(c)` arbitrary)
    with `c ≡ 5 (mod 8)`, and let `x, y, z ≥ 1` satisfy Terai's equation `x² + b^y = c^z`.
    Then unconditionally:
    1. `gcd(x, b) = 1` and `gcd(x, c) = 1`, with `2 ∣ x`;
    2. `y ≡ 2 (mod 4)` and `z ≡ 2 (mod 4)`, i.e., `y = 2r` and `z = 2k` with `r, k ≥ 1` odd. -/
theorem terai_parity_lock_5mod8 {a b c x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (_hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hsol : x * x + b ^ y = c ^ z) :
    Nat.Coprime x b ∧ Nat.Coprime x c ∧ (∃ x0 : Nat, x = 2 * x0) ∧
    y % 4 = 2 ∧ z % 4 = 2 ∧
    (∃ r k : Nat, 1 ≤ r ∧ 1 ≤ k ∧ r % 2 = 1 ∧ k % 2 = 1 ∧ y = 2 * r ∧ z = 2 * k) := by
  have ⟨hb3, hc5_ge, _⟩ := ppt_c_lt_b_sq hppt
  obtain ⟨hb_odd, hc_odd, hcop_bc, _, m, n, _, hnm, hcop_mn, _, _, hb_mn, hc_mn⟩ :=
    primitive_pythagorean_param hppt
  have hcop_xb : Nat.Coprime x b := by
    apply nat_coprime_of_no_common_div
    intro d hdx hdb
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdb (by omega)
      obtain ⟨p, hp, hpd⟩ := exists_nat_prime_dvd (by omega : 2 ≤ d)
      have hpx : p ∣ x := Nat.dvd_trans hpd hdx
      have hpb : p ∣ b := Nat.dvd_trans hpd hdb
      have hp_by : p ∣ b ^ y := by
        cases y with | zero => omega | succ y' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hpb _
      have hp_cz : p ∣ c ^ z := by
        rw [← hsol]; exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hpx x) hp_by
      have hpc : p ∣ c := nat_prime_dvd_pow hp z hp_cz
      have hpg : p ∣ Nat.gcd b c := Nat.dvd_gcd hpb hpc
      rw [hcop_bc] at hpg
      have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  have hcop_xc : Nat.Coprime x c := by
    apply nat_coprime_of_no_common_div
    intro d hdx hdc
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdc (by omega)
      obtain ⟨p, hp, hpd⟩ := exists_nat_prime_dvd (by omega : 2 ≤ d)
      have hpx : p ∣ x := Nat.dvd_trans hpd hdx
      have hpc : p ∣ c := Nat.dvd_trans hpd hdc
      have hp_cz : p ∣ c ^ z := by
        cases z with | zero => omega | succ z' => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hpc _
      have hp_by : p ∣ b ^ y := by
        have hsub : b ^ y = c ^ z - x * x := by omega
        rw [hsub]; exact Nat.dvd_sub hp_cz (Nat.dvd_mul_right_of_dvd hpx x)
      have hpb : p ∣ b := nat_prime_dvd_pow hp y hp_by
      have hpg : p ∣ Nat.gcd b c := Nat.dvd_gcd hpb hpc
      rw [hcop_bc] at hpg
      have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  have hx_even : ∃ x0 : Nat, x = 2 * x0 := by
    have hby_odd : (b ^ y) % 2 = 1 := nat_odd_pow hb_odd y
    have hcz_odd : (c ^ z) % 2 = 1 := nat_odd_pow hc_odd z
    have hmod2 : (x * x + b ^ y) % 2 = (c ^ z) % 2 := by rw [hsol]
    rw [Nat.add_mod, nat_sq_mod2, hby_odd, hcz_odd] at hmod2
    have hx0 : x % 2 = 0 := by omega
    exact ⟨x / 2, by omega⟩
  obtain ⟨p, hp, hpc, hp5⟩ := exists_prime_dvd_5_mod8_of_hypotenuse hcop_mn hc_mn hc5
  have hb_mod8 := ppt_b_mod8_of_c_5mod8 hppt hc5
  obtain ⟨q, hq, hqb, hq_mod8⟩ := exists_prime_dvd_3_or_5_mod8 hb_mod8
  -- Cast equation `x² + b^y = c^z` to `Int`
  have hsol_int : (x : Int) * (x : Int) + (b : Int) ^ y = (c : Int) ^ z := by
    rw [← nat_cast_pow b y, ← nat_cast_pow c z]
    have : (x : Int) * (x : Int) + ((b ^ y : Nat) : Int) = ((x * x + b ^ y : Nat) : Int) := by simp
    rw [this, hsol]
  have hb_add_int : (b : Int) + (n : Int) * (n : Int) = (m : Int) * (m : Int) := by
    have hle : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have : b + n * n = m * m := by omega
    have hcast : ((b + n * n : Nat) : Int) = ((m * m : Nat) : Int) := by rw [this]
    simpa using hcast
  have hc_eq_int : (c : Int) = (m : Int) * (m : Int) + (n : Int) * (n : Int) := by
    have hcast : ((c : Nat) : Int) = ((m * m + n * n : Nat) : Int) := by rw [hc_mn]
    simpa using hcast
  -- Helper: `(A - B) ∣ (A^k - B^k)` in `Int`
  have hpow_diff : ∀ (d A B : Int) (k : Nat), (d ∣ A - B) → (d ∣ A ^ k - B ^ k) := by
    intro d A B k hdAB
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ s ih =>
      rw [Int.pow_succ, Int.pow_succ]
      rcases hdAB with ⟨q1, hq1⟩
      rcases ih with ⟨q2, hq2⟩
      exact ⟨A ^ s * q1 + q2 * B, by grind⟩
  -- Modulo `p ∣ c`: `b = c - 2 n² ≡ -2 n² (mod p)`, and `p ∤ n`
  have hp_int_c : (p : Int) ∣ (c : Int) := Int.ofNat_dvd.mpr hpc
  have hp_b_cong : (p : Int) ∣ ((b : Int) - (-(2 * ((n : Int) * (n : Int))))) := by
    have hid : (b : Int) - (-(2 * ((n : Int) * (n : Int)))) = (c : Int) := by omega
    rw [hid]; exact hp_int_c
  have hp_not_n : ¬((p : Int) ∣ (n : Int)) := by
    intro hpn
    have hpn_nat : p ∣ n := Int.ofNat_dvd.mp hpn
    have hpm2 : p ∣ m * m := by
      have : m * m = c - n * n := by omega
      rw [this]; exact Nat.dvd_sub hpc (Nat.dvd_mul_right_of_dvd hpn_nat n)
    have hpm_nat : p ∣ m := by rcases nat_prime_dvd_mul hp hpm2 with h | h <;> exact h
    have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm_nat hpn_nat
    rw [hcop_mn] at hpg
    have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  -- Modulo `q ∣ b`: `c = b + 2 n² ≡ 2 n² (mod q)`
  have hq_int_b : (q : Int) ∣ (b : Int) := Int.ofNat_dvd.mpr hqb
  have hq_c_cong : (q : Int) ∣ ((c : Int) - (2 * ((n : Int) * (n : Int)))) := by
    have hid : (c : Int) - (2 * ((n : Int) * (n : Int))) = (b : Int) := by omega
    rw [hid]; exact hq_int_b
  -- 1. Prove `y` is even (`y % 2 = 0`)
  have hy_even : y % 2 = 0 := by
    by_contra hy_odd_neg
    let t := y / 2
    have hy_eq : y = 2 * t + 1 := by dsimp [t]; omega
    have hcz_div : (p : Int) ∣ (c : Int) ^ z := by
      cases z with
      | zero => omega
      | succ z' =>
        rw [Int.pow_succ]
        rcases hp_int_c with ⟨qc, hqc⟩
        exact ⟨((c : Int) ^ z') * qc, by rw [hqc]; grind⟩
    have hby_cong := hpow_diff (p : Int) (b : Int) (-(2 * ((n : Int) * (n : Int)))) y hp_b_cong
    have hneg_odd : (-(2 * ((n : Int) * (n : Int)))) ^ (2 * t + 1) =
        -(2 * ((((2 : Int) ^ t) * ((n : Int) ^ (2 * t + 1))) *
               (((2 : Int) ^ t) * ((n : Int) ^ (2 * t + 1))))) := by
      induction t with
      | zero => simp [Int.pow_succ]
      | succ s ih =>
        have hstep : 2 * (s + 1) + 1 = ((2 * s + 1) + 1) + 1 := by omega
        rw [hstep, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ (2 : Int) s,
            Int.pow_succ (n : Int), Int.pow_succ (n : Int)]
        grind
    let W := ((2 : Int) ^ t) * ((n : Int) ^ (2 * t + 1))
    have hx2_mod_p : (p : Int) ∣ ((x : Int) * (x : Int) - 2 * (W * W)) := by
      rw [hy_eq] at hby_cong hsol_int
      rw [hneg_odd] at hby_cong
      rcases hcz_div with ⟨q1, hq1⟩
      rcases hby_cong with ⟨q2, hq2⟩
      refine ⟨q1 - q2, ?_⟩
      dsimp [W] at hq2 ⊢
      grind
    have hpx := (two_not_sq_mod_prime_3_or_5_mod8 hp (.inr hp5) hx2_mod_p).1
    have hpx_nat : p ∣ x := Int.ofNat_dvd.mp hpx
    have hpg : p ∣ Nat.gcd x c := Nat.dvd_gcd hpx_nat hpc
    rw [hcop_xc] at hpg
    have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  -- 2. Prove `z` is even (`z % 2 = 0`)
  have hz_even : z % 2 = 0 := by
    by_contra hz_odd_neg
    let s := z / 2
    have hz_eq : z = 2 * s + 1 := by dsimp [s]; omega
    have hby_div : (q : Int) ∣ (b : Int) ^ y := by
      cases y with
      | zero => omega
      | succ y' =>
        rw [Int.pow_succ]
        rcases hq_int_b with ⟨qb, hqb'⟩
        exact ⟨((b : Int) ^ y') * qb, by rw [hqb']; grind⟩
    have hcz_cong := hpow_diff (q : Int) (c : Int) (2 * ((n : Int) * (n : Int))) z hq_c_cong
    have hpos_odd : (2 * ((n : Int) * (n : Int))) ^ (2 * s + 1) =
        2 * ((((2 : Int) ^ s) * ((n : Int) ^ (2 * s + 1))) *
             (((2 : Int) ^ s) * ((n : Int) ^ (2 * s + 1)))) := by
      induction s with
      | zero => simp [Int.pow_succ]
      | succ t ih =>
        have hstep : 2 * (t + 1) + 1 = ((2 * t + 1) + 1) + 1 := by omega
        rw [hstep, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ (2 : Int) t,
            Int.pow_succ (n : Int), Int.pow_succ (n : Int)]
        grind
    let W := ((2 : Int) ^ s) * ((n : Int) ^ (2 * s + 1))
    have hx2_mod_q : (q : Int) ∣ ((x : Int) * (x : Int) - 2 * (W * W)) := by
      rw [hz_eq] at hcz_cong hsol_int
      rw [hpos_odd] at hcz_cong
      rcases hcz_cong with ⟨q1, hq1⟩
      rcases hby_div with ⟨q2, hq2⟩
      refine ⟨q1 - q2, ?_⟩
      dsimp [W] at hq1 ⊢
      grind
    have hqx := (two_not_sq_mod_prime_3_or_5_mod8 hq hq_mod8 hx2_mod_q).1
    have hqx_nat : q ∣ x := Int.ofNat_dvd.mp hqx
    have hqg : q ∣ Nat.gcd x b := Nat.dvd_gcd hqx_nat hqb
    rw [hcop_xb] at hqg
    have := Nat.le_of_dvd (by decide) hqg; have := hq.1; omega
  -- 3. Set `y = 2r`, `z = 2k` (`r, k ≥ 1`): `(x, b^r, c^k)` is a primitive Pythagorean triple!
  let r := y / 2
  let k := z / 2
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hy_2r : y = 2 * r := by dsimp [r]; omega
  have hz_2k : z = 2 * k := by dsimp [k]; omega
  have hpow_sq : ∀ (base m0 : Nat), base ^ (2 * m0) = (base ^ m0) * (base ^ m0) := by
    intro base m0
    induction m0 with
    | zero => rfl
    | succ s ih =>
      have hstep : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
      rw [hstep, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]
      grind
  have hppt_rk : IsPrimitivePythagorean x (b ^ r) (c ^ k) := by
    have hbr1 : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
    have hck1 : 1 ≤ c ^ k := Nat.one_le_pow k c (by omega)
    have heq_rk : x * x + (b ^ r) * (b ^ r) = (c ^ k) * (c ^ k) := by
      rw [← hpow_sq b r, ← hpow_sq c k, ← hy_2r, ← hz_2k]; exact hsol
    have hcop_xbr : Nat.Coprime x (b ^ r) := Nat.Coprime.pow_right r hcop_xb
    exact ⟨_hx, hbr1, hck1, heq_rk, hx_even, hcop_xbr⟩
  obtain ⟨_, _, _, _, U, V, hV1, hVU, hcop_UV, _, _, hbr_UV, hck_UV⟩ :=
    primitive_pythagorean_param hppt_rk
  -- `2 U² = c^k + b^r` and `2 V² = c^k - b^r`
  have hVU_sq : V * V ≤ U * U := Nat.mul_le_mul (by omega) (by omega)
  have h2U2 : 2 * ((U : Int) * (U : Int)) = (c : Int) ^ k + (b : Int) ^ r := by
    have hnat : 2 * (U * U) = c ^ k + b ^ r := by omega
    rw [← nat_cast_pow c k, ← nat_cast_pow b r]
    have hcast : ((2 * (U * U) : Nat) : Int) = ((c ^ k + b ^ r : Nat) : Int) := by rw [hnat]
    simpa using hcast
  have h2V2 : 2 * ((V : Int) * (V : Int)) = (c : Int) ^ k - (b : Int) ^ r := by
    have hbr_le_ck : b ^ r ≤ c ^ k := by omega
    have hnat : 2 * (V * V) + b ^ r = c ^ k := by omega
    rw [← nat_cast_pow c k, ← nat_cast_pow b r]
    have hcast : ((2 * (V * V) + b ^ r : Nat) : Int) = ((c ^ k : Nat) : Int) := by rw [hnat]
    have : 2 * ((V : Int) * (V : Int)) + ((b ^ r : Nat) : Int) = ((c ^ k : Nat) : Int) := by
      simpa using hcast
    omega
  -- 4. Prove `r` is odd (`r % 2 = 1`)
  have hr_odd : r % 2 = 1 := by
    by_contra hr_even_neg
    let t := r / 2
    have hr_eq : r = 2 * t := by dsimp [t]; omega
    have hck_div : (p : Int) ∣ (c : Int) ^ k := by
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hk', Int.pow_succ]
      rcases hp_int_c with ⟨qc, hqc⟩
      exact ⟨((c : Int) ^ k') * qc, by rw [hqc]; grind⟩
    have hbr_cong := hpow_diff (p : Int) (b : Int) (-(2 * ((n : Int) * (n : Int)))) r hp_b_cong
    have hneg_even : (-(2 * ((n : Int) * (n : Int)))) ^ (2 * t) =
        (((2 : Int) ^ t) * ((n : Int) ^ (2 * t))) *
        (((2 : Int) ^ t) * ((n : Int) ^ (2 * t))) := by
      induction t with
      | zero => simp
      | succ s ih =>
        have hstep : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
        rw [hstep, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ (2 : Int) s,
            Int.pow_succ (n : Int), Int.pow_succ (n : Int)]
        grind
    let X := ((2 : Int) ^ t) * ((n : Int) ^ (2 * t))
    have hX2_mod_p : (p : Int) ∣ (X * X - 2 * ((U : Int) * (U : Int))) := by
      rw [hr_eq] at hbr_cong h2U2
      rw [hneg_even] at hbr_cong
      rcases hck_div with ⟨q1, hq1⟩
      rcases hbr_cong with ⟨q2, hq2⟩
      refine ⟨-(q1 + q2), ?_⟩
      dsimp [X] at hq2 ⊢
      grind
    have hpU := (two_not_sq_mod_prime_3_or_5_mod8 hp (.inr hp5) hX2_mod_p).2
    have hpU_nat : p ∣ U := Int.ofNat_dvd.mp hpU
    have hp_ck_nat : p ∣ c ^ k := by
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hk', Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hpc _
    have hpV2 : p ∣ V * V := by
      have : V * V = c ^ k - U * U := by omega
      rw [this]; exact Nat.dvd_sub hp_ck_nat (Nat.dvd_mul_right_of_dvd hpU_nat U)
    have hpV_nat : p ∣ V := by rcases nat_prime_dvd_mul hp hpV2 with h | h <;> exact h
    have hpg : p ∣ Nat.gcd U V := Nat.dvd_gcd hpU_nat hpV_nat
    rw [hcop_UV] at hpg
    have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  -- 5. Prove `k` is odd (`k % 2 = 1`)
  have hk_odd : k % 2 = 1 := by
    by_contra hk_even_neg
    let s := k / 2
    have hk_eq : k = 2 * s := by dsimp [s]; omega
    have hbr_div : (q : Int) ∣ (b : Int) ^ r := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [hr', Int.pow_succ]
      rcases hq_int_b with ⟨qb, hqb'⟩
      exact ⟨((b : Int) ^ r') * qb, by rw [hqb']; grind⟩
    have hck_cong := hpow_diff (q : Int) (c : Int) (2 * ((n : Int) * (n : Int))) k hq_c_cong
    have hpos_even : (2 * ((n : Int) * (n : Int))) ^ (2 * s) =
        (((2 : Int) ^ s) * ((n : Int) ^ (2 * s))) *
        (((2 : Int) ^ s) * ((n : Int) ^ (2 * s))) := by
      induction s with
      | zero => simp
      | succ t ih =>
        have hstep : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
        rw [hstep, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ (2 : Int) t,
            Int.pow_succ (n : Int), Int.pow_succ (n : Int)]
        grind
    let X := ((2 : Int) ^ s) * ((n : Int) ^ (2 * s))
    have hX2_mod_q : (q : Int) ∣ (X * X - 2 * ((V : Int) * (V : Int))) := by
      rw [hk_eq] at hck_cong h2V2
      rw [hpos_even] at hck_cong
      rcases hck_cong with ⟨q1, hq1⟩
      rcases hbr_div with ⟨q2, hq2⟩
      refine ⟨q2 - q1, ?_⟩
      dsimp [X] at hq1 ⊢
      grind
    have hqV := (two_not_sq_mod_prime_3_or_5_mod8 hq hq_mod8 hX2_mod_q).2
    have hqV_nat : q ∣ V := Int.ofNat_dvd.mp hqV
    have hq_br_nat : q ∣ b ^ r := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [hr', Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hqb _
    have hqU2 : q ∣ U * U := by
      have : U * U = b ^ r + V * V := by omega
      rw [this]; exact Nat.dvd_add hq_br_nat (Nat.dvd_mul_right_of_dvd hqV_nat V)
    have hqU_nat : q ∣ U := by rcases nat_prime_dvd_mul hq hqU2 with h | h <;> exact h
    have hqg : q ∣ Nat.gcd U V := Nat.dvd_gcd hqU_nat hqV_nat
    rw [hcop_UV] at hqg
    have := Nat.le_of_dvd (by decide) hqg; have := hq.1; omega
  have hy4 : y % 4 = 2 := by omega
  have hz4 : z % 4 = 2 := by omega
  exact ⟨hcop_xb, hcop_xc, hx_even, hy4, hz4, r, k, hr1, hk1, hr_odd, hk_odd, hy_2r, hz_2k⟩

end TeraiConjecture
