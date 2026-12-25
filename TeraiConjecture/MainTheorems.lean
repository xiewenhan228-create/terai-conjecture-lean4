module

/-
  TeraiConjecture/MainTheorems.lean
  Assembly of the four global Terai uniqueness theorems (Theorems 1.1, 1.2, 1.3 and
  Corollary 1.4) in pure core Lean 4 (`v4.37.1`, `Init` only, zero `Lean.ofReduceBool`),
  combining:
    - Theorem 2.1 (`terai_parity_lock_5mod8`, unconditional)
    - Theorem 3.1 (`terai_diagonal_lucas_reduction`, unconditional)
    - Proposition 3.2 (`y = 2`, `z = 2`, and `z = 6` under `RadicalNonDegenerate b c`, unconditional)
    - Radical family discharges (`RadicalFamilies.lean`, unconditional)
    - `BHVLucas4kSpec` (the specialized Bilu-Hanrot-Voutier 2001 primitive prime divisor
      property for imaginary-quadratic integer Lucas sequences `U_{4k}(-2 d₀, c)` at
      indices `4k ≥ 20`, i.e., odd `k ≥ 5`).
-/

public import TeraiConjecture.RadicalFamilies

@[expose] public section

namespace TeraiConjecture

open GInt IntUFD

/-- Explicit pure-proposition specification of Bilu-Hanrot-Voutier (*J. Reine Angew. Math.*
    **539** (2001), 75-122, Theorems 1.1, 1.3, and 1.4) specialized to imaginary-quadratic
    integer Lucas sequences `U_n(P, Q)` (`P = -2 d₀`, `Q = c₀² + d₀² ≥ 5` odd,
    `gcd(c₀, d₀) = 1`, `1 ≤ d₀ < c₀`, `P² - 4Q = -4 c₀² < 0`, `gcd(P, Q) = 1`) at indices
    `4k ≥ 20` (`k ≥ 5` odd, where zero defective Lucas pairs exist): `U_{4k}(P, Q)` admits
    at least one primitive prime divisor `q`. -/
def BHVLucas4kSpec : Prop :=
  ∀ (c0 d0 k : Nat),
    1 ≤ d0 → d0 < c0 → Nat.Coprime c0 d0 → (c0 + d0) % 2 = 1 →
    5 ≤ c0 * c0 + d0 * d0 →
    5 ≤ k → k % 2 = 1 →
    let P : Int := -(2 * (d0 : Int))
    let Q : Int := ((c0 * c0 + d0 * d0 : Nat) : Int)
    ∃ q : Nat, IsNatPrime q ∧
      ((q : Int) ∣ lucasU P Q (4 * k)) ∧
      (∀ m : Nat, 1 ≤ m → m < 4 * k → ¬((q : Int) ∣ lucasU P Q m))

/-- **Theorem 1.1 (Master Radical-Obstruction Criterion for Terai's Conjecture)**:
    Assume `BHVLucas4kSpec`. Let `(a, b, c)` be *any* primitive Pythagorean triple
    (`ω(b)` and `ω(c)` completely unrestricted) with `c ≡ 5 (mod 8)` satisfying
    `RadicalNonDegenerate b c`. Then for all positive integers `x, y, z ≥ 1`,
    `x² + b^y = c^z ↔ (x = a ∧ y = 2 ∧ z = 2)`. -/
theorem terai_master_radical_criterion
    (hBHV : BHVLucas4kSpec) {a b c x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hrad : RadicalNonDegenerate b c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) := by
  constructor
  · intro hsol
    obtain ⟨hcop_xb, _, hx_even, _, _, r, k, hr1, hk1, hr_odd, hk_odd, hy_2r, hz_2k⟩ :=
      terai_parity_lock_5mod8 hppt hc5 hx hy hz hsol
    -- Split `k` (`k ≥ 1` odd) into `k = 1` (`z = 2`), `k = 3` (`z = 6`), or `k ≥ 5` (`4k ≥ 20`)!
    by_cases hk_eq1 : k = 1
    · have hz2 : z = 2 := by omega
      subst hz2
      obtain ⟨hxa, hy2⟩ := (terai_z_eq_two_unconditional hppt hc5 hx hy).mp hsol
      exact ⟨hxa, hy2, rfl⟩
    · by_cases hk_eq3 : k = 3
      · have hz6 : z = 6 := by omega
        subst hz6
        exact absurd hsol (terai_z_eq_six_unconditional hppt hc5 hrad hx hy)
      · exfalso
        have hk5 : 5 ≤ k := by omega
        have hsol_rk : x * x + (b ^ r) * (b ^ r) = (c ^ k) * (c ^ k) := by
          rw [← nat_pow_two_mul b r, ← nat_pow_two_mul c k, ← hy_2r, ← hz_2k]
          exact hsol
        obtain ⟨c0, d0, hd0_1, hd0_lt, hcop_cd, hcd_odd, hcd_sq, _, hrad_sub, _,
                hlu4_dvd, _, ε, hε_sign, hlu_4k⟩ :=
          terai_diagonal_lucas_reduction hppt hc5 hx hx_even hcop_xb hr_odd hk_odd hsol_rk
        have hrad_sup := hrad c0 d0 hd0_1 hd0_lt hcop_cd hcd_sq hrad_sub
        have hc5_ge := (ppt_c_lt_b_sq hppt).2.1
        have hcd_ge5 : 5 ≤ c0 * c0 + d0 * d0 := by rw [hcd_sq]; exact hc5_ge
        obtain ⟨q, hq, hq_4k, hq_prim⟩ :=
          hBHV c0 d0 k hd0_1 hd0_lt hcop_cd hcd_odd hcd_ge5 hk5 hk_odd
        let P : Int := -(2 * (d0 : Int))
        let Q : Int := (c : Int)
        have hQ_cd : ((c0 * c0 + d0 * d0 : Nat) : Int) = Q :=
          congrArg (fun n : Nat => (n : Int)) hcd_sq
        rw [hQ_cd] at hq_4k hq_prim
        have hnot_2k : ¬((q : Int) ∣ lucasU P Q (2 * k)) :=
          hq_prim (2 * k) (by omega) (by omega)
        have hnot_4 : ¬((q : Int) ∣ lucasU P Q 4) :=
          hq_prim 4 (by decide) (by omega)
        -- From `q ∣ lucasU P Q (4k) = (ε * 2 * b^r) * lucasU P Q (2k)` and `q ∤ lucasU P Q (2k)`,
        -- `q` divides `ε * 2 * b^r`, hence `q ∣ 2 * b^r`!
        rw [hlu_4k] at hq_4k
        have hq_2br_int : (q : Int) ∣ (ε * (2 * ((b ^ r : Nat) : Int))) := by
          rcases int_prime_dvd_mul hq hq_4k with h1 | h2
          · exact h1
          · exact absurd h2 hnot_2k
        have hq_2br_nat : q ∣ 2 * (b ^ r) := by
          apply Int.ofNat_dvd.mp
          rcases hq_2br_int with ⟨w, hw⟩
          rcases hε_sign with rfl | rfl
          · refine ⟨w, ?_⟩; simp at hw ⊢; grind
          · refine ⟨-w, ?_⟩; simp at hw ⊢; grind
        -- Either `q = 2` or `q ∣ b^r` (`⟹ q ∣ b ⟹ q ∣ (c0² - d0²)`); in BOTH cases
        -- `q ∣ 2 * (c0² - d0²) ∣ lucasU P Q 4`, contradicting `hnot_4`!
        have hq_dvd_2D : q ∣ 2 * (c0 * c0 - d0 * d0) := by
          rcases nat_prime_dvd_mul hq hq_2br_nat with hq2 | hq_br
          · exact Nat.dvd_mul_right_of_dvd hq2 _
          · have hqb : q ∣ b := nat_prime_dvd_pow hq r hq_br
            have hqD : q ∣ (c0 * c0 - d0 * d0) := hrad_sup q hq hqb
            exact Nat.dvd_mul_left_of_dvd hqD 2
        have hq_dvd_2D_int : (q : Int) ∣ (2 * ((c0 * c0 - d0 * d0 : Nat) : Int)) := by
          have := Int.ofNat_dvd.mpr hq_dvd_2D
          simpa using this
        have hq_4 : (q : Int) ∣ lucasU P Q 4 := by
          rcases hq_dvd_2D_int with ⟨w1, hw1⟩
          rcases hlu4_dvd with ⟨w2, hw2⟩
          exact ⟨w1 * w2, by rw [hw2, hw1, Int.mul_assoc]⟩
        exact hnot_4 hq_4
  · rintro ⟨rfl, rfl, rfl⟩
    rcases hppt with ⟨_, _, _, heq_abc, _, _⟩
    have hc2 : c ^ (2 : Nat) = c * c := by simp [Nat.pow_succ]
    have hb2 : b ^ (2 : Nat) = b * b := by simp [Nat.pow_succ]
    rw [hc2, hb2, heq_abc]

/-- **Theorem 1.2 (Complete Resolution of Terai's Conjecture for ALL `ω(b) ≤ 2` with `c ≡ 5 (mod 8)`)**:
    Assume `BHVLucas4kSpec`. Let `(a, b, c)` be any primitive Pythagorean triple with
    `c ≡ 5 (mod 8)` (arbitrary composite hypotenuse `c`) and `b = p^α * q^β` (`p, q` primes,
    `α ≥ 1`, `β ≥ 0`). Then `x² + b^y = c^z ↔ (x = a ∧ y = 2 ∧ z = 2)`. -/
theorem terai_omega_b_le_two
    (hBHV : BHVLucas4kSpec) {a b c p q α β x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hp : IsNatPrime p) (hq : IsNatPrime q) (hα : 1 ≤ α)
    (hb_eq : b = (p ^ α) * (q ^ β))
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) :=
  terai_master_radical_criterion hBHV hppt hc5
    (radical_nondegenerate_omega_b_le_two hppt hp hq hα hb_eq) hx hy hz

/-- **Theorem 1.3 (Composite Hypotenuse `c = q₁^{γ₁} * q₂^{γ₂}` with No Upper Bound on `ω(b)`)**:
    Assume `BHVLucas4kSpec`. Let `(a, b, c)` be any primitive Pythagorean triple with
    `c = q₁^{γ₁} * q₂^{γ₂} ≡ 5 (mod 8)` (`q₁ ≠ q₂` odd primes, `u₁² + v₁² = q₁^{γ₁}`,
    `u₂² + v₂² = q₂^{γ₂}` primitive, `b = |(u₁² - v₁²)(u₂² - v₂²) - (2 u₁ v₁)(2 u₂ v₂)|`,
    `gcd(u₁² - v₁², u₂ v₂) = 1`, `gcd(u₂² - v₂², u₁ v₁) = 1`, no upper bound on `ω(b)`).
    Then `x² + b^y = c^z ↔ (x = a ∧ y = 2 ∧ z = 2)`. -/
theorem terai_composite_c_unbounded_omega_b
    (hBHV : BHVLucas4kSpec) {a b c q1 q2 γ1 γ2 u1 v1 u2 v2 x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hq1 : IsNatPrime q1) (hq2 : IsNatPrime q2) (hq12 : q1 ≠ q2)
    (hq1_odd : q1 % 2 = 1) (hq2_odd : q2 % 2 = 1)
    (hγ1 : 1 ≤ γ1) (hγ2 : 1 ≤ γ2)
    (hv1 : 1 ≤ v1) (hvu1 : v1 < u1) (hcop1 : Nat.Coprime u1 v1)
    (hsq1 : u1 * u1 + v1 * v1 = q1 ^ γ1)
    (hv2 : 1 ≤ v2) (hvu2 : v2 < u2) (hcop2 : Nat.Coprime u2 v2)
    (hsq2 : u2 * u2 + v2 * v2 = q2 ^ γ2)
    (hcross1 : Nat.Coprime (u1 * u1 - v1 * v1) (u2 * v2))
    (hcross2 : Nat.Coprime (u2 * u2 - v2 * v2) (u1 * v1))
    (hb_def : b = (((u1 * u1 - v1 * v1 : Nat) : Int) * ((u2 * u2 - v2 * v2 : Nat) : Int) -
                   ((2 * u1 * v1 : Nat) : Int) * ((2 * u2 * v2 : Nat) : Int)).natAbs)
    (hc_def : c = (q1 ^ γ1) * (q2 ^ γ2))
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) :=
  terai_master_radical_criterion hBHV hppt hc5
    (radical_nondegenerate_two_prime_power_hypotenuse hq1 hq2 hq12 hq1_odd hq2_odd hγ1 hγ2
      hv1 hvu1 hcop1 hsq1 hv2 hvu2 hcop2 hsq2 hcross1 hcross2 hb_def hc_def) hx hy hz

/-- **Corollary 1.4 (Prime-Power Hypotenuse `c = q^γ ≡ 5 (mod 8)`, No Upper Bound on `ω(b)`)**:
    Assume `BHVLucas4kSpec`. Let `(a, b, c)` be any primitive Pythagorean triple with
    `c = q^γ ≡ 5 (mod 8)` (`q` prime, `γ ≥ 1`, `ω(b)` arbitrary).
    Then `x² + b^y = c^z ↔ (x = a ∧ y = 2 ∧ z = 2)`. -/
theorem terai_prime_power_hypotenuse
    (hBHV : BHVLucas4kSpec) {a b c q γ x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hq : IsNatPrime q) (hγ : 1 ≤ γ) (hc_eq : c = q ^ γ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) :=
  terai_master_radical_criterion hBHV hppt hc5
    (radical_nondegenerate_prime_power_hypotenuse hppt hq hγ hc_eq) hx hy hz

end TeraiConjecture
