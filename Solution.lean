module

public import TeraiConjecture.MainTheorems

@[expose] public section

/-!
# Solution Module for Palomar / Comparator

Supplies pure-kernel (`propext`, `Quot.sound`, `Classical.choice` only; zero `sorry`,
zero `Lean.ofReduceBool`) proofs of all 11 declarations in `Challenge.lean`.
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

def IsPrimitivePythagorean (a b c : Nat) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a * a + b * b = c * c ∧ IsEvenNat a ∧ IsCoprimeNat a b

def RadicalNonDegenerate (b c : Nat) : Prop :=
  ∀ (c0 d0 D : Nat),
    1 ≤ d0 → d0 < c0 → IsCoprimeNat c0 d0 →
    c0 * c0 + d0 * d0 = c →
    D + d0 * d0 = c0 * c0 →
    (∀ p : Nat, IsNatPrime p → p ∣ D → p ∣ b) →
    (∀ p : Nat, IsNatPrime p → p ∣ b → p ∣ D)

def lucasU (P Q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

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

/-! ### Bridge Equivalences between Challenge and Internal Predicates -/

private theorem to_internal_prime {p : Nat} (h : IsNatPrime p) :
    TeraiConjecture.IntUFD.IsNatPrime p := h

private theorem of_internal_prime {p : Nat} (h : TeraiConjecture.IntUFD.IsNatPrime p) :
    IsNatPrime p := h

private theorem to_nat_coprime {a b : Nat} (h : IsCoprimeNat a b) : Nat.Coprime a b :=
  TeraiConjecture.nat_coprime_of_no_common_div h

private theorem of_nat_coprime {a b : Nat} (h : Nat.Coprime a b) : IsCoprimeNat a b := by
  intro d hda hdb
  have hdg : d ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
  rw [h] at hdg
  exact Nat.eq_one_of_dvd_one hdg

private theorem to_internal_ppt {a b c : Nat} (h : IsPrimitivePythagorean a b c) :
    TeraiConjecture.IsPrimitivePythagorean a b c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, to_nat_coprime h.2.2.2.2.2⟩

private theorem to_mod8_5 {c : Nat} (h : Is5Mod8 c) : c % 8 = 5 := by
  rcases h with ⟨k, rfl⟩; omega

private theorem to_odd_mod2 {n : Nat} (h : IsOddNat n) : n % 2 = 1 := by
  rcases h with ⟨k, rfl⟩; omega

private theorem of_odd_mod2 {n : Nat} (h : n % 2 = 1) : IsOddNat n :=
  ⟨n / 2, by omega⟩

private theorem of_mod4_2 {n : Nat} (h : n % 4 = 2) : Is2Mod4 n :=
  ⟨n / 4, by omega⟩

private theorem lucasU_eq (P Q : Int) : ∀ n : Nat,
    lucasU P Q n = TeraiConjecture.lucasU P Q n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold lucasU TeraiConjecture.lucasU
    rw [lucasU_eq P Q (n + 1), lucasU_eq P Q n]

private theorem to_internal_radical {b c : Nat} (h : RadicalNonDegenerate b c) :
    TeraiConjecture.RadicalNonDegenerate b c := by
  intro c0 d0 hd0 hlt hcop hsq hsub
  have hd_le_c : d0 * d0 ≤ c0 * c0 := Nat.mul_le_mul (by omega) (by omega)
  have hD_add : (c0 * c0 - d0 * d0) + d0 * d0 = c0 * c0 := by omega
  exact h c0 d0 (c0 * c0 - d0 * d0) hd0 hlt (of_nat_coprime hcop) hsq hD_add hsub

private theorem of_internal_radical {b c : Nat} (h : TeraiConjecture.RadicalNonDegenerate b c) :
    RadicalNonDegenerate b c := by
  intro c0 d0 D hd0 hlt hcop hsq hD_add hsub
  have hD_eq : D = c0 * c0 - d0 * d0 := by omega
  rw [hD_eq] at hsub ⊢
  exact h c0 d0 hd0 hlt (to_nat_coprime hcop) hsq hsub

private theorem to_internal_bhv (h : BHVLucas4kSpec) : TeraiConjecture.BHVLucas4kSpec := by
  intro c0 d0 k hd0 hlt hcop hodd hge5 hk5 hk_odd
  obtain ⟨q, hq, hq_4k, hq_prim⟩ :=
    h c0 d0 k hd0 hlt (of_nat_coprime hcop) (of_odd_mod2 hodd) hge5 hk5 (of_odd_mod2 hk_odd)
  refine ⟨q, to_internal_prime hq, ?_, ?_⟩
  · rwa [← lucasU_eq]
  · intro m hm1 hmlt
    rw [← lucasU_eq]
    exact hq_prim m hm1 hmlt

private theorem hb_def_to_natAbs {u1 v1 u2 v2 A1 A2 b : Nat}
    (hA1 : A1 + v1 * v1 = u1 * u1) (hA2 : A2 + v2 * v2 = u2 * u2)
    (hb : b + (2 * u1 * v1) * (2 * u2 * v2) = A1 * A2 ∨
          b + A1 * A2 = (2 * u1 * v1) * (2 * u2 * v2)) :
    b = (((u1 * u1 - v1 * v1 : Nat) : Int) * ((u2 * u2 - v2 * v2 : Nat) : Int) -
         ((2 * u1 * v1 : Nat) : Int) * ((2 * u2 * v2 : Nat) : Int)).natAbs := by
  have hA1_eq : u1 * u1 - v1 * v1 = A1 := by omega
  have hA2_eq : u2 * u2 - v2 * v2 = A2 := by omega
  rw [hA1_eq, hA2_eq]
  let B1 := 2 * u1 * v1
  let B2 := 2 * u2 * v2
  change b + B1 * B2 = A1 * A2 ∨ b + A1 * A2 = B1 * B2 at hb
  rcases hb with h1 | h2
  · have hint : (A1 : Int) * (A2 : Int) - (B1 : Int) * (B2 : Int) = (b : Int) := by
      have hcast := congrArg (fun n : Nat => (n : Int)) h1
      dsimp [B1, B2] at hcast ⊢
      grind
    change b = ((A1 : Int) * (A2 : Int) - (B1 : Int) * (B2 : Int)).natAbs
    rw [hint]; rfl
  · have hint : (A1 : Int) * (A2 : Int) - (B1 : Int) * (B2 : Int) = -(b : Int) := by
      have hcast := congrArg (fun n : Nat => (n : Int)) h2
      dsimp [B1, B2] at hcast ⊢
      grind
    change b = ((A1 : Int) * (A2 : Int) - (B1 : Int) * (B2 : Int)).natAbs
    rw [hint, Int.natAbs_neg]; rfl

/-! ### Proofs of All 11 Challenge Theorems -/

theorem chal_thm_parity_lock_5mod8 {a b c x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hsol : x * x + b ^ y = c ^ z) :
    IsCoprimeNat x b ∧ IsCoprimeNat x c ∧ Is2Mod4 y ∧ Is2Mod4 z := by
  obtain ⟨hxb, hxc, _, hy4, hz4, _⟩ :=
    TeraiConjecture.terai_parity_lock_5mod8 (to_internal_ppt hppt) (to_mod8_5 hc5) hx hy hz hsol
  exact ⟨of_nat_coprime hxb, of_nat_coprime hxc, of_mod4_2 hy4, of_mod4_2 hz4⟩

theorem chal_prop_y_eq_two {a b c x z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hx : 1 ≤ x) (hz : 1 ≤ z) :
    x * x + b ^ (2 : Nat) = c ^ z ↔ (x = a ∧ z = 2) :=
  TeraiConjecture.terai_y_eq_two_unconditional (to_internal_ppt hppt) (to_mod8_5 hc5) hx hz

theorem chal_prop_z_eq_two {a b c x y : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x * x + b ^ y = c ^ (2 : Nat) ↔ (x = a ∧ y = 2) :=
  TeraiConjecture.terai_z_eq_two_unconditional (to_internal_ppt hppt) (to_mod8_5 hc5) hx hy

theorem chal_prop_z_eq_six {a b c x y : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hrad : RadicalNonDegenerate b c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x * x + b ^ y ≠ c ^ (6 : Nat) :=
  TeraiConjecture.terai_z_eq_six_unconditional
    (to_internal_ppt hppt) (to_mod8_5 hc5) (to_internal_radical hrad) hx hy

theorem chal_lemma_odd_prime_pow_sq_squeeze {p α t Y : Nat}
    (hp : IsNatPrime p) (hp_odd : IsOddNat p) (hα : 1 ≤ α)
    (hY3 : 3 ≤ Y) (hY_odd : IsOddNat Y) :
    p ^ (2 * t) + 1 ≠ p ^ (2 * α) + Y * Y :=
  TeraiConjecture.odd_prime_pow_sq_squeeze
    (to_internal_prime hp) (to_odd_mod2 hp_odd) hα hY3 (to_odd_mod2 hY_odd)

theorem chal_prop_radical_omega_b_le_two {a b c p q α β : Nat}
    (hppt : IsPrimitivePythagorean a b c)
    (hp : IsNatPrime p) (hq : IsNatPrime q) (hα : 1 ≤ α)
    (hb_eq : b = (p ^ α) * (q ^ β)) :
    RadicalNonDegenerate b c :=
  of_internal_radical (TeraiConjecture.radical_nondegenerate_omega_b_le_two
    (to_internal_ppt hppt) (to_internal_prime hp) (to_internal_prime hq) hα hb_eq)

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
  have hA1_eq : u1 * u1 - v1 * v1 = A1 := by omega
  have hA2_eq : u2 * u2 - v2 * v2 = A2 := by omega
  exact of_internal_radical (TeraiConjecture.radical_nondegenerate_two_prime_power_hypotenuse
    (to_internal_prime hq1) (to_internal_prime hq2) hq12
    (to_odd_mod2 hq1_odd) (to_odd_mod2 hq2_odd) hγ1 hγ2
    hv1 hvu1 (to_nat_coprime hcop1) hsq1
    hv2 hvu2 (to_nat_coprime hcop2) hsq2
    (by rw [hA1_eq]; exact to_nat_coprime hcross1)
    (by rw [hA2_eq]; exact to_nat_coprime hcross2)
    (hb_def_to_natAbs hA1 hA2 hb_def) hc_def)

theorem chal_thm1_master_radical_terai
    (hBHV : BHVLucas4kSpec) {a b c x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hrad : RadicalNonDegenerate b c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) :=
  TeraiConjecture.terai_master_radical_criterion
    (to_internal_bhv hBHV) (to_internal_ppt hppt) (to_mod8_5 hc5)
    (to_internal_radical hrad) hx hy hz

theorem chal_thm2_omega_b_le_two_terai
    (hBHV : BHVLucas4kSpec) {a b c p q α β x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hp : IsNatPrime p) (hq : IsNatPrime q) (hα : 1 ≤ α)
    (hb_eq : b = (p ^ α) * (q ^ β))
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) :=
  TeraiConjecture.terai_omega_b_le_two
    (to_internal_bhv hBHV) (to_internal_ppt hppt) (to_mod8_5 hc5)
    (to_internal_prime hp) (to_internal_prime hq) hα hb_eq hx hy hz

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
  have hA1_eq : u1 * u1 - v1 * v1 = A1 := by omega
  have hA2_eq : u2 * u2 - v2 * v2 = A2 := by omega
  exact TeraiConjecture.terai_composite_c_unbounded_omega_b
    (to_internal_bhv hBHV) (to_internal_ppt hppt) (to_mod8_5 hc5)
    (to_internal_prime hq1) (to_internal_prime hq2) hq12
    (to_odd_mod2 hq1_odd) (to_odd_mod2 hq2_odd) hγ1 hγ2
    hv1 hvu1 (to_nat_coprime hcop1) hsq1
    hv2 hvu2 (to_nat_coprime hcop2) hsq2
    (by rw [hA1_eq]; exact to_nat_coprime hcross1)
    (by rw [hA2_eq]; exact to_nat_coprime hcross2)
    (hb_def_to_natAbs hA1 hA2 hb_def) hc_def hx hy hz

theorem chal_cor4_prime_power_c_terai
    (hBHV : BHVLucas4kSpec) {a b c q γ x y z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : Is5Mod8 c)
    (hq : IsNatPrime q) (hγ : 1 ≤ γ) (hc_eq : c = q ^ γ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    x * x + b ^ y = c ^ z ↔ (x = a ∧ y = 2 ∧ z = 2) :=
  TeraiConjecture.terai_prime_power_hypotenuse
    (to_internal_bhv hBHV) (to_internal_ppt hppt) (to_mod8_5 hc5)
    (to_internal_prime hq) hγ hc_eq hx hy hz

end TeraiConjectureChallenge
