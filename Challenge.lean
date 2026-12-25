module

@[expose] public section

/-!
# Terai's Conjecture on `x² + b^y = c^z` for Primitive Pythagorean Triples with `c ≡ 5 (mod 8)`

Self-contained Challenge module (importing only core Lean 4 `Init`, zero external or internal
dependencies, zero totalized division `/`, modulo `%`, or truncated `Nat` subtraction `-`)
stating 11 formal theorems:

1. **Seven completely unconditional theorems** (`chal_thm_parity_lock_5mod8` through
   `chal_prop_radical_composite_c`): universal exponent lock `y ≡ z ≡ 2 (mod 4)` for all
   `c ≡ 5 (mod 8)` (`ω(b)`, `ω(c)` arbitrary), uniqueness at `y = 2` and `z = 2`, impossibility
   at `z = 6` across all `y ≥ 1` under `RadicalNonDegenerate b c`, the square-squeeze lemma
   `p^(2t) + 1 ≠ p^(2α) + Y²`, and radical non-degeneracy for all `ω(b) ≤ 2` (`b = p^α q^β`)
   and for Gaussian-product legs `b = |(u₁² - v₁²)(u₂² - v₂²) - (2u₁v₁)(2u₂v₂)|` of
   cross-coprime composite hypotenuses `c = q₁^{γ₁} q₂^{γ₂}` (no upper bound on `ω(b)`).
2. **Four global Terai uniqueness theorems** (`chal_thm1_master_radical_terai`,
   `chal_thm2_omega_b_le_two_terai`, `chal_thm3_composite_c_unbounded_omega_b_terai`,
   `chal_cor4_prime_power_c_terai`), explicitly parameterized by `BHVLucas4kSpec`
   (the specialized primitive prime divisor theorem of Bilu, Hanrot, and Voutier,
   *J. Reine Angew. Math.* **539** (2001), 75-122, for `U_{4k}(-2 d₀, c)` at odd `k ≥ 5`).
-/

namespace TeraiConjectureChallenge

def IsNatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsCoprimeNat (a b : Nat) : Prop :=
  ∀ d : Nat, d ∣ a → d ∣ b → d = 1

def IsOddNat (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k + 1

def IsEvenNat (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k

def Is2Mod4 (n : Nat) : Prop :=
  ∃ k : Nat, n = 4 * k + 2

def Is5Mod8 (n : Nat) : Prop :=
  ∃ k : Nat, n = 8 * k + 5

/-- A primitive Pythagorean triple `(a, b, c)` with `a` even, `a² + b² = c²`, `gcd(a, b) = 1`. -/
def IsPrimitivePythagorean (a b c : Nat) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a * a + b * b = c * c ∧ IsEvenNat a ∧ IsCoprimeNat a b

/-- Radical non-degeneracy predicate on `(b, c)`: for every primitive sum-of-two-squares
    representation `c = c₀² + d₀²` (`1 ≤ d₀ < c₀`, `gcd(c₀, d₀) = 1`) with diagonal
    difference `D` (`D + d₀² = c₀²`), `rad(D) ⊆ rad(b)` implies `rad(b) ⊆ rad(D)`. -/
def RadicalNonDegenerate (b c : Nat) : Prop :=
  ∀ (c0 d0 D : Nat),
    1 ≤ d0 → d0 < c0 → IsCoprimeNat c0 d0 →
    c0 * c0 + d0 * d0 = c →
    D + d0 * d0 = c0 * c0 →
    (∀ p : Nat, IsNatPrime p → p ∣ D → p ∣ b) →
    (∀ p : Nat, IsNatPrime p → p ∣ b → p ∣ D)

/-- First-kind integer Lucas sequence `U_n(P, Q)` (`U₀ = 0`, `U₁ = 1`, `U_{n+2} = P U_{n+1} - Q U_n`). -/
def lucasU (P Q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- Explicit pure-proposition specification of Bilu-Hanrot-Voutier (*J. Reine Angew. Math.*
    **539** (2001), 75-122, Theorems 1.1 and 1.3) specialized to imaginary-quadratic integer
    Lucas sequences `U_{4k}(-2 d₀, c₀² + d₀²)` at indices `4k ≥ 20` (`k ≥ 5` odd), where
    zero defective Lucas pairs exist. -/
def BHVLucas4kSpec : Prop :=
  ∀ (c0 d0 k : Nat),
    1 ≤ d0 → d0 < c0 → IsCoprimeNat c0 d0 → IsOddNat (c0 + d0) →
    5 ≤ c0 * c0 + d0 * d0 →
    5 ≤ k → IsOddNat k →
    let P : Int := -(2 * Int.ofNat d0)
    let Q : Int := Int.ofNat (c0 * c0 + d0 * d0)
    ∃ q : Nat, IsNatPrime q ∧
      (Int.ofNat q ∣ lucasU P Q (4 * k)) ∧
      (∀ m : Nat, 1 ≤ m → m < 4 * k → ¬(Int.ofNat q ∣ lucasU P Q m))

/-- **Theorem 2.1 (Unconditional)**: Universal exponent lock `y ≡ 2 (mod 4)` and `z ≡ 2 (mod 4)`
    for every primitive Pythagorean triple `(a, b, c)` with `c ≡ 5 (mod 8)`. -/
theorem chal_thm_parity_lock_5mod8 {a b c x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hsol : x * x + b ^ y = c ^ z) :
    IsCoprimeNat x b ∧ IsCoprimeNat x c ∧ Is2Mod4 y ∧ Is2Mod4 z := by
  sorry

/-- **Proposition 3.2(1) (Unconditional)**: Complete resolution at `y = 2` for all `c ≡ 5 (mod 8)`. -/
theorem chal_prop_y_eq_two {a b c x z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hx : 1 ≤ x) (hz : 1 ≤ z) :
    x * x + b ^ (2 : Nat) = c ^ z ↔ (x = a ∧ z = 2) := by
  sorry

/-- **Proposition 3.2(2) (Unconditional)**: Complete resolution at `z = 2` for all `c ≡ 5 (mod 8)`. -/
theorem chal_prop_z_eq_two {a b c x y : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x * x + b ^ y = c ^ (2 : Nat) ↔ (x = a ∧ y = 2) := by
  sorry

/-- **Proposition 3.2(3) (Unconditional)**: Complete impossibility of `x² + b^y = c^6` across
    all `x, y ≥ 1` for every radical-non-degenerate triple with `c ≡ 5 (mod 8)`. -/
theorem chal_prop_z_eq_six {a b c x y : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hrad : RadicalNonDegenerate b c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x * x + b ^ y ≠ c ^ (6 : Nat) := by
  sorry

/-- **Lemma 4.1 (Unconditional)**: Odd-prime-power square-squeeze impossibility
    `p^(2t) + 1 ≠ p^(2α) + Y²` for every odd prime `p`, `α ≥ 1`, and odd `Y ≥ 3`. -/
theorem chal_lemma_odd_prime_pow_sq_squeeze {p α t Y : Nat}
    (hp : IsNatPrime p) (hp_odd : IsOddNat p) (hα : 1 ≤ α)
    (hY3 : 3 ≤ Y) (hY_odd : IsOddNat Y) :
    p ^ (2 * t) + 1 ≠ p ^ (2 * α) + Y * Y := by
  sorry

/-- **Proposition 4.2 (Unconditional)**: `RadicalNonDegenerate b c` holds automatically for
    every primitive Pythagorean triple `(a, b, c)` whose odd leg satisfies `ω(b) ≤ 2`
    (`b = p^α * q^β`, arbitrary `α ≥ 1, β ≥ 0`, arbitrary composite `c`). -/
theorem chal_prop_radical_omega_b_le_two {a b c p q α β : Nat}
    (hppt : IsPrimitivePythagorean a b c)
    (hp : IsNatPrime p) (hq : IsNatPrime q) (hα : 1 ≤ α)
    (hb_eq : b = (p ^ α) * (q ^ β)) :
    RadicalNonDegenerate b c := by
  sorry

/-- **Proposition 4.4 (Unconditional)**: `RadicalNonDegenerate b c` holds for `c = q₁^{γ₁} * q₂^{γ₂}`
    (`q₁^{γ₁} = u₁² + v₁²`, `q₂^{γ₂} = u₂² + v₂²` cross-coprime) and Gaussian-product odd leg
    `b = |(u₁² - v₁²)(u₂² - v₂²) - (2u₁v₁)(2u₂v₂)|`, with no upper-bound hypothesis on `ω(b)`. -/
theorem chal_prop_radical_composite_c
    {q1 q2 γ1 γ2 u1 v1 u2 v2 A1 A2 b c : Nat}
    (hq1 : IsNatPrime q1) (hq2 : IsNatPrime q2) (hq12 : q1 ≠ q2)
    (hq1_odd : IsOddNat q1) (hq2_odd : IsOddNat q2)
    (hγ1 : 1 ≤ γ1) (hγ2 : 1 ≤ γ2)
    (hv1 : 1 ≤ v1) (hvu1 : v1 < u1) (hcop1 : IsCoprimeNat u1 v1)
    (hsq1 : u1 * u1 + v1 * v1 = q1 ^ γ1) (hA1 : A1 + v1 * v1 = u1 * u1)
    (hv2 : 1 ≤ v2) (hvu2 : v2 < u2) (hcop2 : IsCoprimeNat u2 v2)
    (hsq2 : u2 * u2 + v2 * v2 = q2 ^ γ2) (hA2 : A2 + v2 * v2 = u2 * u2)
    (hcross1 : IsCoprimeNat A1 (u2 * v2))
    (hcross2 : IsCoprimeNat A2 (u1 * v1))
    (hb_def : b + (2 * u1 * v1) * (2 * u2 * v2) = A1 * A2 ∨
              b + A1 * A2 = (2 * u1 * v1) * (2 * u2 * v2))
    (hc_def : c = (q1 ^ γ1) * (q2 ^ γ2)) :
    RadicalNonDegenerate b c := by
  sorry

/-- **Theorem 1.1 (Conditional on `BHVLucas4kSpec`)**: Master radical-obstruction resolution of
    Terai's conjecture `x² + b^y = c^z` for arbitrary `ω(b)` and `ω(c)` with `c ≡ 5 (mod 8)`. -/
theorem chal_thm1_master_radical_terai
    (hBHV : BHVLucas4kSpec) {a b c x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hrad : RadicalNonDegenerate b c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) := by
  sorry

/-- **Theorem 1.2 (Conditional on `BHVLucas4kSpec`)**: Resolution of Terai's conjecture for
    ALL primitive Pythagorean triples with `c ≡ 5 (mod 8)` and `ω(b) ≤ 2` (`b = p^α * q^β`
    for arbitrary primes `p, q` and arbitrary `α ≥ 1, β ≥ 0`, arbitrary composite `c`). -/
theorem chal_thm2_omega_b_le_two_terai
    (hBHV : BHVLucas4kSpec) {a b c p q α β x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hp : IsNatPrime p) (hq : IsNatPrime q) (hα : 1 ≤ α)
    (hb_eq : b = (p ^ α) * (q ^ β))
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) := by
  sorry

/-- **Theorem 1.3 (Conditional on `BHVLucas4kSpec`)**: Terai uniqueness for `c = q₁^{γ₁} * q₂^{γ₂} ≡ 5 (mod 8)`
    and Gaussian-product leg `b = |(u₁²-v₁²)(u₂²-v₂²) - (2u₁v₁)(2u₂v₂)|` (no upper bound on `ω(b)`). -/
theorem chal_thm3_composite_c_unbounded_omega_b_terai
    (hBHV : BHVLucas4kSpec) {a b c q1 q2 γ1 γ2 u1 v1 u2 v2 A1 A2 x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hq1 : IsNatPrime q1) (hq2 : IsNatPrime q2) (hq12 : q1 ≠ q2)
    (hq1_odd : IsOddNat q1) (hq2_odd : IsOddNat q2)
    (hγ1 : 1 ≤ γ1) (hγ2 : 1 ≤ γ2)
    (hv1 : 1 ≤ v1) (hvu1 : v1 < u1) (hcop1 : IsCoprimeNat u1 v1)
    (hsq1 : u1 * u1 + v1 * v1 = q1 ^ γ1) (hA1 : A1 + v1 * v1 = u1 * u1)
    (hv2 : 1 ≤ v2) (hvu2 : v2 < u2) (hcop2 : IsCoprimeNat u2 v2)
    (hsq2 : u2 * u2 + v2 * v2 = q2 ^ γ2) (hA2 : A2 + v2 * v2 = u2 * u2)
    (hcross1 : IsCoprimeNat A1 (u2 * v2))
    (hcross2 : IsCoprimeNat A2 (u1 * v1))
    (hb_def : b + (2 * u1 * v1) * (2 * u2 * v2) = A1 * A2 ∨
              b + A1 * A2 = (2 * u1 * v1) * (2 * u2 * v2))
    (hc_def : c = (q1 ^ γ1) * (q2 ^ γ2))
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) := by
  sorry

/-- **Corollary 1.4 (Conditional on `BHVLucas4kSpec`)**: Resolution of Terai's conjecture for
    all prime-power hypotenuses `c = q^γ ≡ 5 (mod 8)` with arbitrary `ω(b)`. -/
theorem chal_cor4_prime_power_c_terai
    (hBHV : BHVLucas4kSpec) {a b c q γ x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hq : IsNatPrime q) (hγ : 1 ≤ γ) (hc_eq : c = q ^ γ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) := by
  sorry

end TeraiConjectureChallenge
