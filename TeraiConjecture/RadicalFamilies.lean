module

/-
  TeraiConjecture/RadicalFamilies.lean
  Unconditional pure-kernel proofs discharging `RadicalNonDegenerate b c` (and uniqueness
  of the radical-admissible primitive sum-of-two-squares representation `(m, n)`) across
  three major infinite families of primitive Pythagorean triples with `c ≡ 5 (mod 8)`:
    1. All two-prime-power legs `ω(b) ≤ 2` (`b = p^α * q^β` for arbitrary `α ≥ 1, β ≥ 0`
       and arbitrary composite hypotenuse `c`), via the elementary square-squeeze lemma
       `odd_prime_pow_sq_squeeze` (`p^(2t) + 1 ≠ p^(2α) + Y²` for all odd `Y ≥ 3`).
    2. All prime-power hypotenuses `ω(c) = 1` (`c = q^γ`, arbitrary `ω(b)`), via unique
       factorization of split rational primes in `Z[i]`.
    3. All composite two-prime-power hypotenuses `ω(c) = 2` (`c = q₁^{γ₁} * q₂^{γ₂}` with
       cross-leg coprimality `gcd(A₁, u₂ v₂) = gcd(A₂, u₁ v₁) = 1` and *unbounded* `ω(b)`),
       via exact two-orbit classification in `Z[i]` and `gcd(b, b') = 1`.
-/

public import TeraiConjecture.DiagonalAndLucas

@[expose] public section

namespace TeraiConjecture

open GInt IntUFD

/-! ### Part 1: Elementary Square-Squeeze Lemma and All `ω(b) ≤ 2` Families -/

theorem nat_pow_two_mul (x : Nat) : ∀ k : Nat, x ^ (2 * k) = (x ^ k) * (x ^ k)
  | 0 => rfl
  | k + 1 => by
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hstep, Nat.pow_succ, Nat.pow_succ, nat_pow_two_mul x k, Nat.pow_succ]
    grind

theorem nat_pow_ge_three_of_ge3 {p : Nat} (hp3 : 3 ≤ p) : ∀ α : Nat, 1 ≤ α → 3 ≤ p ^ α
  | 0, h => by omega
  | 1, _ => by simpa [Nat.pow_succ] using hp3
  | k + 2, _ => by
    have ih := nat_pow_ge_three_of_ge3 hp3 (k + 1) (by omega)
    rw [Nat.pow_succ]
    have : 3 * 3 ≤ (p ^ (k + 1)) * p := Nat.mul_le_mul ih hp3
    omega

/-- **Square-Squeeze Lemma**: For every odd prime `p`, integer `α ≥ 1`, `t ≥ 0`, and
    odd integer `Y ≥ 3`, `p^(2t) + 1 ≠ p^(2α) + Y²`. -/
theorem odd_prime_pow_sq_squeeze {p α t Y : Nat}
    (hp : IsNatPrime p) (hp_odd : p % 2 = 1) (hα : 1 ≤ α)
    (hY3 : 3 ≤ Y) (hY_odd : Y % 2 = 1) :
    p ^ (2 * t) + 1 ≠ p ^ (2 * α) + Y * Y := by
  intro heq
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let pt := p ^ t
  let pa := p ^ α
  have hpt_sq : p ^ (2 * t) = pt * pt := nat_pow_two_mul p t
  have hpa_sq : p ^ (2 * α) = pa * pa := nat_pow_two_mul p α
  rw [hpt_sq, hpa_sq] at heq
  have hpa3 : 3 ≤ pa := nat_pow_ge_three_of_ge3 hp3 α hα
  have hpa2_ge9 : 9 ≤ pa * pa := Nat.mul_le_mul hpa3 hpa3
  have hY2_ge9 : 9 ≤ Y * Y := Nat.mul_le_mul hY3 hY3
  have hY_lt_pt : Y < pt := by
    by_contra hge
    have hge' : pt ≤ Y := by omega
    have : pt * pt ≤ Y * Y := Nat.mul_le_mul hge' hge'
    omega
  have hα_lt_t : α < t := by
    by_contra hge
    have hge' : t ≤ α := by omega
    obtain ⟨d, hd⟩ : ∃ d, α = t + d := ⟨α - t, by omega⟩
    have hpd1 : 1 ≤ p ^ d := Nat.one_le_pow d p (by omega)
    have hpt_le_pa : pt ≤ pa := by
      dsimp [pt, pa]; rw [hd, Nat.pow_add]
      have : pt * 1 ≤ pt * (p ^ d) := Nat.mul_le_mul_left pt hpd1
      dsimp [pt] at this; omega
    have : pt * pt ≤ pa * pa := Nat.mul_le_mul hpt_le_pa hpt_le_pa
    omega
  obtain ⟨d, hd_eq⟩ : ∃ d, t = α + d := ⟨t - α, by omega⟩
  have hpa2_dvd_diff : (pa * pa) ∣ (Y * Y - 1) := by
    have hdiff_eq : Y * Y - 1 = pt * pt - pa * pa := by omega
    rw [hdiff_eq]
    have hpt_mul : pt = pa * (p ^ d) := by dsimp [pt, pa]; rw [hd_eq, Nat.pow_add]
    refine ⟨(p ^ d) * (p ^ d) - 1, ?_⟩
    rw [Nat.mul_sub_left_distrib, hpt_mul]
    have hid : (pa * (p ^ d)) * (pa * (p ^ d)) = (pa * pa) * ((p ^ d) * (p ^ d)) := by grind
    rw [hid]; omega
  have hY2_fac : Y * Y - 1 = (Y - 1) * (Y + 1) := by
    let m := Y - 1
    have hm : Y = m + 1 := by dsimp [m]; omega
    rw [hm]; grind
  rw [hY2_fac] at hpa2_dvd_diff
  have hpa2_pow : pa * pa = p ^ (2 * α) := hpa_sq.symm
  -- Either `p^(2α) ∣ (Y - 1)` or `p^(2α) ∣ (Y + 1)`
  have hdvd_either : (pa * pa) ∣ (Y - 1) ∨ (pa * pa) ∣ (Y + 1) := by
    by_cases hp_ym1 : p ∣ (Y - 1)
    · left
      have hcop_yp1 : Nat.Coprime p (Y + 1) := by
        unfold Nat.Coprime
        let g := Nat.gcd p (Y + 1)
        have hg1 : g ∣ p := Nat.gcd_dvd_left p (Y + 1)
        have hg2 : g ∣ (Y + 1) := Nat.gcd_dvd_right p (Y + 1)
        rcases hp.2 g hg1 with h1 | hpeq
        · exact h1
        · exfalso
          rw [hpeq] at hg2
          have hp2 : p ∣ (Y + 1) - (Y - 1) := Nat.dvd_sub hg2 hp_ym1
          have hsub2 : (Y + 1) - (Y - 1) = 2 := by omega
          rw [hsub2] at hp2
          have := Nat.le_of_dvd (by decide) hp2
          omega
      have hcop_pa2 : Nat.Coprime (pa * pa) (Y + 1) := by
        rw [hpa2_pow]; exact Nat.Coprime.pow_left (2 * α) hcop_yp1
      exact nat_coprime_dvd_of_dvd_mul hcop_pa2
        (by rw [Nat.mul_comm (Y + 1) (Y - 1)]; exact hpa2_dvd_diff)
    · right
      have hcop_ym1 : Nat.Coprime p (Y - 1) := by
        unfold Nat.Coprime
        let g := Nat.gcd p (Y - 1)
        have hg1 : g ∣ p := Nat.gcd_dvd_left p (Y - 1)
        have hg2 : g ∣ (Y - 1) := Nat.gcd_dvd_right p (Y - 1)
        rcases hp.2 g hg1 with h1 | hpeq
        · exact h1
        · exfalso; rw [hpeq] at hg2; exact hp_ym1 hg2
      have hcop_pa2 : Nat.Coprime (pa * pa) (Y - 1) := by
        rw [hpa2_pow]; exact Nat.Coprime.pow_left (2 * α) hcop_ym1
      exact nat_coprime_dvd_of_dvd_mul hcop_pa2 hpa2_dvd_diff
  have h2pa2_le_Yp1 : 2 * (pa * pa) ≤ Y + 1 := by
    have hpa2_odd : (pa * pa) % 2 = 1 := by
      rw [hpa2_pow]; exact nat_odd_pow hp_odd (2 * α)
    rcases hdvd_either with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_pos : 1 ≤ k :=
        Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at hk; omega)
      have hk_even : k % 2 = 0 := by
        have hym1_ev : (Y - 1) % 2 = 0 := by omega
        rw [hk, Nat.mul_mod, hpa2_odd] at hym1_ev
        omega
      have hk2 : 2 ≤ k := by omega
      have hmul : (pa * pa) * 2 ≤ (pa * pa) * k := Nat.mul_le_mul_left (pa * pa) hk2
      omega
    · have hk_pos : 1 ≤ k :=
        Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at hk; omega)
      have hk_even : k % 2 = 0 := by
        have hyp1_ev : (Y + 1) % 2 = 0 := by omega
        rw [hk, Nat.mul_mod, hpa2_odd] at hyp1_ev
        omega
      have hk2 : 2 ≤ k := by omega
      have hmul : (pa * pa) * 2 ≤ (pa * pa) * k := Nat.mul_le_mul_left (pa * pa) hk2
      omega
  have h2pa2_le_pt : 2 * (pa * pa) ≤ pt := by omega
  -- Now `(pt - 1)² = pt² - 2 pt + 1 < pt² - pa² + 1 = Y²` while `Y ≤ pt - 1`, contradiction!
  have hY_le_ptm1 : Y ≤ pt - 1 := by omega
  have hY2_le : Y * Y ≤ (pt - 1) * (pt - 1) := Nat.mul_le_mul hY_le_ptm1 hY_le_ptm1
  have hptm1_sq : (pt - 1) * (pt - 1) + 2 * pt = pt * pt + 1 := by
    let m := pt - 1
    have hm : pt = m + 1 := by dsimp [m]; omega
    rw [hm]; grind
  omega

theorem eq_prime_pow_of_only_prime_div {p n : Nat}
    (hp : IsNatPrime p) (hn1 : 1 ≤ n)
    (honly : ∀ r : Nat, IsNatPrime r → r ∣ n → r = p) :
    ∃ t : Nat, n = p ^ t := by
  have wf : ∀ m : Nat, 1 ≤ m → (∀ r : Nat, IsNatPrime r → r ∣ m → r = p) →
      ∃ t : Nat, m = p ^ t := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm1 hm_only
      by_cases hm_eq1 : m = 1
      · exact ⟨0, hm_eq1⟩
      · obtain ⟨r, hr, k, hk_eq⟩ := exists_nat_prime_dvd (by omega : 2 ≤ m)
        have hrp : r = p := hm_only r hr ⟨k, hk_eq⟩
        subst hrp
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hz : k = 0 := by omega
          subst hz
          simp at hk_eq
          omega
        have hk_lt : k < m := by
          rw [hk_eq]
          have : 1 * k < r * k := Nat.mul_lt_mul_of_pos_right (by have := hr.1; omega) (by omega)
          omega
        have hk_only : ∀ q : Nat, IsNatPrime q → q ∣ k → q = r := by
          intro q hq hqk
          exact hm_only q hq (Nat.dvd_trans hqk ⟨r, by rw [hk_eq, Nat.mul_comm]⟩)
        obtain ⟨t0, ht0⟩ := ih k hk_lt hk1 hk_only
        exact ⟨t0 + 1, by rw [hk_eq, ht0, Nat.pow_succ, Nat.mul_comm]⟩
  exact wf n hn1 honly

theorem coprime_prod_eq_prime_pow_one {p t X_plus X_minus : Nat}
    (hp : IsNatPrime p) (hxm1 : 1 ≤ X_minus) (hlt : X_minus < X_plus)
    (hcop : Nat.Coprime X_plus X_minus) (hprod : X_plus * X_minus = p ^ t) :
    X_minus = 1 ∧ X_plus = p ^ t := by
  have hxm_eq1 : X_minus = 1 := by
    by_contra hne1
    obtain ⟨r1, hr1, hr1_xm⟩ := exists_nat_prime_dvd (by omega : 2 ≤ X_minus)
    obtain ⟨r2, hr2, hr2_xp⟩ := exists_nat_prime_dvd (by omega : 2 ≤ X_plus)
    have hr1_pt : r1 ∣ p ^ t := Nat.dvd_trans hr1_xm ⟨X_plus, by rw [← hprod, Nat.mul_comm]⟩
    have hr2_pt : r2 ∣ p ^ t := Nat.dvd_trans hr2_xp ⟨X_minus, hprod.symm⟩
    have hr1_p : r1 ∣ p := nat_prime_dvd_pow hr1 t hr1_pt
    have hr2_p : r2 ∣ p := nat_prime_dvd_pow hr2 t hr2_pt
    have hr1_eq : r1 = p := by
      rcases hp.2 r1 hr1_p with h1 | heq
      · have := hr1.1; omega
      · exact heq
    have hr2_eq : r2 = p := by
      rcases hp.2 r2 hr2_p with h1 | heq
      · have := hr2.1; omega
      · exact heq
    rw [hr1_eq] at hr1_xm
    rw [hr2_eq] at hr2_xp
    have hpg : p ∣ Nat.gcd X_plus X_minus := Nat.dvd_gcd hr2_xp hr1_xm
    rw [hcop] at hpg
    have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  subst hxm_eq1
  exact ⟨rfl, by simpa using hprod⟩

theorem coprime_split_two_prime_powers {p q α β M N : Nat}
    (hp : IsNatPrime p) (hq : IsNatPrime q) (hpq : p ≠ q)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hcop : Nat.Coprime M N)
    (hprod : M * N = (p ^ α) * (q ^ β)) :
    (M = (p ^ α) * (q ^ β) ∧ N = 1) ∨
    (M = 1 ∧ N = (p ^ α) * (q ^ β)) ∨
    (M = p ^ α ∧ N = q ^ β) ∨
    (M = q ^ β ∧ N = p ^ α) := by
  have hp_pos : 0 < p ^ α := Nat.pow_pos (by have := hp.1; omega)
  have hq_pos : 0 < q ^ β := Nat.pow_pos (by have := hq.1; omega)
  have hMN_pos : 0 < M * N := by rw [hprod]; exact Nat.mul_pos hp_pos hq_pos
  have hp_MN : p ∣ M * N := by
    have hp_pa : p ∣ p ^ α := by
      cases α with | zero => omega | succ a' => exact ⟨p ^ a', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    exact Nat.dvd_trans hp_pa ⟨q ^ β, hprod⟩
  have hq_MN : q ∣ M * N := by
    have hq_qb : q ∣ q ^ β := by
      cases β with | zero => omega | succ b' => exact ⟨q ^ b', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    exact Nat.dvd_trans hq_qb ⟨p ^ α, by rw [hprod, Nat.mul_comm]⟩
  have hcop_pq : Nat.Coprime p q := by
    unfold Nat.Coprime
    let g := Nat.gcd p q
    have hg1 : g ∣ p := Nat.gcd_dvd_left p q
    have hg2 : g ∣ q := Nat.gcd_dvd_right p q
    rcases hp.2 g hg1 with h1 | hpeq
    · exact h1
    · rcases hq.2 g hg2 with h1 | hqeq
      · exact h1
      · exfalso; exact hpq (hpeq.symm.trans hqeq)
  have hcop_pa_qb : Nat.Coprime (p ^ α) (q ^ β) :=
    Nat.Coprime.pow_left α (Nat.Coprime.pow_right β hcop_pq)
  have hpa_split : (p ^ α) ∣ M ∨ (p ^ α) ∣ N := by
    rcases nat_prime_dvd_mul hp hp_MN with hpM | hpN
    · left
      have hcop_pN : Nat.Coprime p N := by
        unfold Nat.Coprime
        let g := Nat.gcd p N
        rcases hp.2 g (Nat.gcd_dvd_left p N) with h1 | hpeq
        · exact h1
        · exfalso
          dsimp [g] at hpeq
          have hpN : p ∣ N := by have := Nat.gcd_dvd_right p N; rwa [hpeq] at this
          have hpg : p ∣ Nat.gcd M N := Nat.dvd_gcd hpM hpN
          rw [hcop] at hpg
          have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
      have hcop_paN : Nat.Coprime (p ^ α) N := Nat.Coprime.pow_left α hcop_pN
      exact nat_coprime_dvd_of_dvd_mul hcop_paN (by rw [Nat.mul_comm, hprod]; exact ⟨q ^ β, rfl⟩)
    · right
      have hcop_pM : Nat.Coprime p M := by
        unfold Nat.Coprime
        let g := Nat.gcd p M
        rcases hp.2 g (Nat.gcd_dvd_left p M) with h1 | hpeq
        · exact h1
        · exfalso
          dsimp [g] at hpeq
          have hpM : p ∣ M := by have := Nat.gcd_dvd_right p M; rwa [hpeq] at this
          have hpg : p ∣ Nat.gcd M N := Nat.dvd_gcd hpM hpN
          rw [hcop] at hpg
          have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
      have hcop_paM : Nat.Coprime (p ^ α) M := Nat.Coprime.pow_left α hcop_pM
      exact nat_coprime_dvd_of_dvd_mul hcop_paM (by rw [hprod]; exact ⟨q ^ β, rfl⟩)
  have hqb_split : (q ^ β) ∣ M ∨ (q ^ β) ∣ N := by
    rcases nat_prime_dvd_mul hq hq_MN with hqM | hqN
    · left
      have hcop_qN : Nat.Coprime q N := by
        unfold Nat.Coprime
        let g := Nat.gcd q N
        rcases hq.2 g (Nat.gcd_dvd_left q N) with h1 | hqeq
        · exact h1
        · exfalso
          dsimp [g] at hqeq
          have hqN : q ∣ N := by have := Nat.gcd_dvd_right q N; rwa [hqeq] at this
          have hqg : q ∣ Nat.gcd M N := Nat.dvd_gcd hqM hqN
          rw [hcop] at hqg
          have := Nat.le_of_dvd (by decide) hqg; have := hq.1; omega
      have hcop_qbN : Nat.Coprime (q ^ β) N := Nat.Coprime.pow_left β hcop_qN
      exact nat_coprime_dvd_of_dvd_mul hcop_qbN
        (by rw [Nat.mul_comm, hprod, Nat.mul_comm]; exact ⟨p ^ α, rfl⟩)
    · right
      have hcop_qM : Nat.Coprime q M := by
        unfold Nat.Coprime
        let g := Nat.gcd q M
        rcases hq.2 g (Nat.gcd_dvd_left q M) with h1 | hqeq
        · exact h1
        · exfalso
          dsimp [g] at hqeq
          have hqM : q ∣ M := by have := Nat.gcd_dvd_right q M; rwa [hqeq] at this
          have hqg : q ∣ Nat.gcd M N := Nat.dvd_gcd hqM hqN
          rw [hcop] at hqg
          have := Nat.le_of_dvd (by decide) hqg; have := hq.1; omega
      have hcop_qbM : Nat.Coprime (q ^ β) M := Nat.Coprime.pow_left β hcop_qM
      exact nat_coprime_dvd_of_dvd_mul hcop_qbM
        (by rw [hprod, Nat.mul_comm]; exact ⟨p ^ α, rfl⟩)
  rcases hpa_split with ⟨m1, hm1⟩ | ⟨n1, hn1⟩ <;> rcases hqb_split with hqM | hqN
  · left
    rw [hm1] at hqM
    obtain ⟨m2, hm2⟩ := nat_coprime_dvd_of_dvd_mul (Nat.Coprime.symm hcop_pa_qb) hqM
    rw [hm2] at hm1
    have h1 : ((p ^ α) * (q ^ β)) * (m2 * N) = ((p ^ α) * (q ^ β)) * 1 := by
      calc ((p ^ α) * (q ^ β)) * (m2 * N) = ((p ^ α) * ((q ^ β) * m2)) * N := by grind
      _ = M * N := by rw [← hm1]
      _ = ((p ^ α) * (q ^ β)) * 1 := by rw [hprod, Nat.mul_one]
    have hm2N : m2 * N = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp_pos hq_pos) h1
    have hN1 : N = 1 := Nat.eq_one_of_mul_eq_one_left hm2N
    have hm2_1 : m2 = 1 := Nat.eq_one_of_mul_eq_one_right hm2N
    rw [hm2_1, Nat.mul_one] at hm1
    exact ⟨hm1, hN1⟩
  · right; right; left
    rcases hqN with ⟨n2, hn2⟩
    have h1 : ((p ^ α) * (q ^ β)) * (m1 * n2) = ((p ^ α) * (q ^ β)) * 1 := by
      calc ((p ^ α) * (q ^ β)) * (m1 * n2) = ((p ^ α) * m1) * ((q ^ β) * n2) := by grind
      _ = M * N := by rw [← hm1, ← hn2]
      _ = ((p ^ α) * (q ^ β)) * 1 := by rw [hprod, Nat.mul_one]
    have hmn1 : m1 * n2 = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp_pos hq_pos) h1
    have hm1_1 : m1 = 1 := Nat.eq_one_of_mul_eq_one_right hmn1
    have hn2_1 : n2 = 1 := Nat.eq_one_of_mul_eq_one_left hmn1
    rw [hm1_1, Nat.mul_one] at hm1
    rw [hn2_1, Nat.mul_one] at hn2
    exact ⟨hm1, hn2⟩
  · right; right; right
    rcases hqM with ⟨m2, hm2⟩
    have h1 : ((p ^ α) * (q ^ β)) * (m2 * n1) = ((p ^ α) * (q ^ β)) * 1 := by
      calc ((p ^ α) * (q ^ β)) * (m2 * n1) = ((q ^ β) * m2) * ((p ^ α) * n1) := by grind
      _ = M * N := by rw [← hm2, ← hn1]
      _ = ((p ^ α) * (q ^ β)) * 1 := by rw [hprod, Nat.mul_one]
    have hmn1 : m2 * n1 = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp_pos hq_pos) h1
    have hm2_1 : m2 = 1 := Nat.eq_one_of_mul_eq_one_right hmn1
    have hn1_1 : n1 = 1 := Nat.eq_one_of_mul_eq_one_left hmn1
    rw [hm2_1, Nat.mul_one] at hm2
    rw [hn1_1, Nat.mul_one] at hn1
    exact ⟨hm2, hn1⟩
  · right; left
    rw [hn1] at hqN
    obtain ⟨n2, hn2⟩ := nat_coprime_dvd_of_dvd_mul (Nat.Coprime.symm hcop_pa_qb) hqN
    rw [hn2] at hn1
    have h1 : ((p ^ α) * (q ^ β)) * (M * n2) = ((p ^ α) * (q ^ β)) * 1 := by
      calc ((p ^ α) * (q ^ β)) * (M * n2) = M * ((p ^ α) * ((q ^ β) * n2)) := by grind
      _ = M * N := by rw [← hn1]
      _ = ((p ^ α) * (q ^ β)) * 1 := by rw [hprod, Nat.mul_one]
    have hMn2 : M * n2 = 1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp_pos hq_pos) h1
    have hM1 : M = 1 := Nat.eq_one_of_mul_eq_one_right hMn2
    have hn2_1 : n2 = 1 := Nat.eq_one_of_mul_eq_one_left hMn2
    rw [hn2_1, Nat.mul_one] at hn1
    exact ⟨hM1, hn1⟩

/-- **Unconditional Radical Non-Degeneracy for ALL `ω(b) ≤ 2` (`b = p^α * q^β`)**:
    For every primitive Pythagorean triple `(a, b, c)` with `b = p^α * q^β` (`p, q` primes,
    `α ≥ 1`, `β ≥ 0`), `RadicalNonDegenerate b c` holds unconditionally! -/
theorem radical_nondegenerate_omega_b_le_two {a b c p q α β : Nat}
    (hppt : IsPrimitivePythagorean a b c)
    (hp : IsNatPrime p) (hq : IsNatPrime q) (hα : 1 ≤ α)
    (hb_eq : b = (p ^ α) * (q ^ β)) :
    RadicalNonDegenerate b c := by
  obtain ⟨hb_odd, hc_odd, _, _, m, n, hn1, hnm, hcop_mn, hmn_odd, _, hb_mn, hc_mn⟩ :=
    primitive_pythagorean_param hppt
  intro c0 d0 hd0_1 hd0_lt hcop_cd hcd_sq hrad_sub
  have hd_le_c : d0 * d0 ≤ c0 * c0 := Nat.mul_le_mul (by omega) (by omega)
  let D := c0 * c0 - d0 * d0
  have hD3 : 3 ≤ D := by
    dsimp [D]
    have hc0_2 : 2 ≤ c0 := by omega
    by_cases hd0_eq1 : d0 = 1
    · subst hd0_eq1
      have : 4 ≤ c0 * c0 := Nat.mul_le_mul hc0_2 hc0_2
      omega
    · have hc0_ge : d0 + 1 ≤ c0 := by omega
      have : (d0 + 1) * (d0 + 1) ≤ c0 * c0 := Nat.mul_le_mul hc0_ge hc0_ge
      have hid : (d0 + 1) * (d0 + 1) = d0 * d0 + 2 * d0 + 1 := by grind
      omega
  -- Helper: every prime dividing `b = p^α * q^β` is `p` (or `q` if `1 ≤ β`)
  have hprime_b_cases : ∀ r : Nat, IsNatPrime r → r ∣ b → r = p ∨ (1 ≤ β ∧ r = q) := by
    intro r hr hrb
    rw [hb_eq] at hrb
    rcases nat_prime_dvd_mul hr hrb with hr_pa | hr_qb
    · have hr_p : r ∣ p := nat_prime_dvd_pow hr α hr_pa
      rcases hp.2 r hr_p with h1 | heq
      · have := hr.1; omega
      · exact .inl heq
    · by_cases hβ0 : β = 0
      · subst hβ0; simp at hr_qb
        have := hr.1; omega
      · have hr_q : r ∣ q := nat_prime_dvd_pow hr β hr_qb
        rcases hq.2 r hr_q with h1 | heq
        · have := hr.1; omega
        · exact .inr ⟨by omega, heq⟩
  -- Case 1: `β = 0` or `p = q` (`ω(b) = 1`)
  by_cases hsingle : β = 0 ∨ p = q
  · obtain ⟨r0, hr0, hr0_D⟩ := exists_nat_prime_dvd (by omega : 2 ≤ D)
    have hr0_b : r0 ∣ b := hrad_sub r0 hr0 hr0_D
    have hr0_eq_p : r0 = p := by
      rcases hprime_b_cases r0 hr0 hr0_b with h1 | ⟨hβ1, h2⟩
      · exact h1
      · rcases hsingle with hβ0 | hpq_eq
        · omega
        · rw [h2, hpq_eq]
    subst hr0_eq_p
    intro r hr hrb
    have hr_eq : r = r0 := by
      rcases hprime_b_cases r hr hrb with h1 | ⟨hβ1, h2⟩
      · exact h1
      · rcases hsingle with hβ0 | hpq_eq
        · omega
        · rw [h2, hpq_eq]
    rw [hr_eq]; exact hr0_D
  · -- Case 2: `1 ≤ β` and `p ≠ q` (`ω(b) = 2`, distinct odd primes `p, q`)
    have hβ1 : 1 ≤ β := by omega
    have hpq_ne : p ≠ q := fun heq => hsingle (.inr heq)
    have hp_odd : p % 2 = 1 := by
      have hp_b : p ∣ b := by
        rw [hb_eq]
        have : p ∣ p ^ α := by
          cases α with | zero => omega | succ a' => exact ⟨p ^ a', by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.dvd_mul_right_of_dvd this (q ^ β)
      rcases hp_b with ⟨k, hk⟩
      rw [hk, Nat.mul_mod] at hb_odd
      by_contra hev
      have h0 : p % 2 = 0 := by omega
      rw [h0] at hb_odd
      omega
    have hq_odd : q % 2 = 1 := by
      have hq_b : q ∣ b := by
        rw [hb_eq]
        have : q ∣ q ^ β := by
          cases β with | zero => omega | succ b' => exact ⟨q ^ b', by rw [Nat.pow_succ, Nat.mul_comm]⟩
        exact Nat.dvd_mul_left_of_dvd this (p ^ α)
      rcases hq_b with ⟨k, hk⟩
      rw [hk, Nat.mul_mod] at hb_odd
      by_contra hev
      have h0 : q % 2 = 0 := by omega
      rw [h0] at hb_odd
      omega
    -- Common refutation when every prime divisor of `D` equals `p1` (where `{p1, q1} = {p, q}`)
    have hrefute : ∀ (p1 q1 α1 β1 : Nat),
        IsNatPrime p1 → IsNatPrime q1 → p1 ≠ q1 →
        p1 % 2 = 1 → q1 % 2 = 1 → 1 ≤ α1 → 1 ≤ β1 →
        b = (p1 ^ α1) * (q1 ^ β1) →
        (∀ r : Nat, IsNatPrime r → r ∣ D → r = p1) → False := by
      intro p1 q1 α1 β1 hp1 hq1 hp1q1 hp1_odd hq1_odd hα1 hβ1 hb_p1q1 honly_p1
      obtain ⟨t, hD_pt⟩ := eq_prime_pow_of_only_prime_div hp1 (by omega : 1 ≤ D) honly_p1
      let X_plus := c0 + d0
      let X_minus := c0 - d0
      have hxm1 : 1 ≤ X_minus := by dsimp [X_minus]; omega
      have hxm_lt_xp : X_minus < X_plus := by dsimp [X_minus, X_plus]; omega
      have hX_prod : X_plus * X_minus = D := by
        dsimp [X_plus, X_minus, D]
        let diff := c0 - d0
        have hc0_eq : c0 = diff + d0 := by dsimp [diff]; omega
        have hid : (c0 + d0) * (c0 - d0) + d0 * d0 = c0 * c0 := by
          change (c0 + d0) * diff + d0 * d0 = c0 * c0
          rw [hc0_eq]; grind
        omega
      have hX_odd : X_plus % 2 = 1 := by
        have hsq : (X_plus * X_plus) % 2 = 1 := by
          have hid : X_plus * X_plus = c + 2 * (c0 * d0) := by
            dsimp [X_plus]; rw [← hcd_sq]; grind
          rw [hid]; omega
        rwa [nat_sq_mod2] at hsq
      have hcop_XX : Nat.Coprime X_plus X_minus := by
        apply nat_coprime_of_no_common_div
        intro g hg1 hg2
        have hg_2c0 : g ∣ 2 * c0 := by
          have : 2 * c0 = X_plus + X_minus := by dsimp [X_plus, X_minus]; omega
          rw [this]; exact Nat.dvd_add hg1 hg2
        have hg_2d0 : g ∣ 2 * d0 := by
          have : 2 * d0 = X_plus - X_minus := by dsimp [X_plus, X_minus]; omega
          rw [this]; exact Nat.dvd_sub hg1 hg2
        have hg_odd : g % 2 = 1 := by
          rcases hg1 with ⟨w, hw⟩
          rw [hw, Nat.mul_mod] at hX_odd
          by_contra hev
          have h0 : g % 2 = 0 := by omega
          rw [h0] at hX_odd
          omega
        have hcop_g2 : Nat.Coprime g 2 := by
          apply nat_coprime_of_no_common_div
          intro d hdg hd2
          have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd2 (by decide)
          by_cases hd_eq2 : d = 2
          · subst hd_eq2
            rcases hdg with ⟨w, hw⟩; omega
          · omega
        have hgc0 : g ∣ c0 := nat_coprime_dvd_of_dvd_mul hcop_g2 hg_2c0
        have hgd0 : g ∣ d0 := nat_coprime_dvd_of_dvd_mul hcop_g2 hg_2d0
        have hgg : g ∣ Nat.gcd c0 d0 := Nat.dvd_gcd hgc0 hgd0
        rw [hcop_cd] at hgg
        exact nat_dvd_one_eq_one hgg
      obtain ⟨hxm_eq1, hxp_eq⟩ :=
        coprime_prod_eq_prime_pow_one hp1 hxm1 hxm_lt_xp hcop_XX (hX_prod.trans hD_pt)
      -- `2 * c = X_plus² + X_minus² = p1^(2t) + 1`
      have h2c_X : 2 * c = p1 ^ (2 * t) + 1 := by
        have hid : X_plus * X_plus + X_minus * X_minus = 2 * (c0 * c0 + d0 * d0) := by
          dsimp [X_plus, X_minus]
          let diff := c0 - d0
          have hc0_eq : c0 = diff + d0 := by dsimp [diff]; omega
          rw [hc0_eq]; grind
        rw [hcd_sq, hxp_eq, hxm_eq1, ← nat_pow_two_mul] at hid
        omega
      -- Also `M = m + n`, `N = m - n` are odd coprime with `M * N = b = p1^α1 * q1^β1`
      -- and `M² + N² = 2 * c`!
      let M := m + n
      let N := m - n
      have hMN_prod : M * N = (p1 ^ α1) * (q1 ^ β1) := by
        have hMN_b : M * N = b := by
          dsimp [M, N]
          let diff := m - n
          have hm_eq : m = diff + n := by dsimp [diff]; omega
          have hid : (m + n) * (m - n) + n * n = m * m := by
            change (m + n) * diff + n * n = m * m
            rw [hm_eq]; grind
          omega
        rw [hMN_b, hb_p1q1]
      have h2c_MN : M * M + N * N = 2 * c := by
        dsimp [M, N]
        let diff := m - n
        have hm_eq : m = diff + n := by dsimp [diff]; omega
        rw [hc_mn, hm_eq]; grind
      have hcop_MN : Nat.Coprime M N := by
        apply nat_coprime_of_no_common_div
        intro g hg1 hg2
        have hg_2m : g ∣ 2 * m := by
          have : 2 * m = M + N := by dsimp [M, N]; omega
          rw [this]; exact Nat.dvd_add hg1 hg2
        have hg_2n : g ∣ 2 * n := by
          have : 2 * n = M - N := by dsimp [M, N]; omega
          rw [this]; exact Nat.dvd_sub hg1 hg2
        have hg_odd : g % 2 = 1 := by
          rcases hg1 with ⟨w, hw⟩
          dsimp [M] at hw
          rw [hw, Nat.mul_mod] at hmn_odd
          by_contra hev
          have h0 : g % 2 = 0 := by omega
          rw [h0] at hmn_odd
          omega
        have hcop_g2 : Nat.Coprime g 2 := by
          apply nat_coprime_of_no_common_div
          intro d hdg hd2
          have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by decide) hd2
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd2 (by decide)
          by_cases hd_eq2 : d = 2
          · subst hd_eq2; rcases hdg with ⟨w, hw⟩; omega
          · omega
        have hgm : g ∣ m := nat_coprime_dvd_of_dvd_mul hcop_g2 hg_2m
        have hgn : g ∣ n := nat_coprime_dvd_of_dvd_mul hcop_g2 hg_2n
        have hgg : g ∣ Nat.gcd m n := Nat.dvd_gcd hgm hgn
        rw [hcop_mn] at hgg
        exact nat_dvd_one_eq_one hgg
      have hsplit := coprime_split_two_prime_powers hp1 hq1 hp1q1 hα1 hβ1 hcop_MN hMN_prod
      have hq1_not_pt : ¬(q1 ∣ p1 ^ (2 * t)) := by
        intro hq_pt
        have hq_p1 : q1 ∣ p1 := nat_prime_dvd_pow hq1 (2 * t) hq_pt
        rcases hp1.2 q1 hq_p1 with h1 | heq
        · have := hq1.1; omega
        · exact hp1q1 heq.symm
      have hY3 : 3 ≤ q1 ^ β1 := nat_pow_ge_three_of_ge3 (by have := hq1.1; omega) β1 hβ1
      have hY_odd : (q1 ^ β1) % 2 = 1 := nat_odd_pow hq1_odd β1
      rcases hsplit with ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩
      · rw [hM, hN] at h2c_MN
        have hpt_eq : p1 ^ (2 * t) = ((p1 ^ α1) * (q1 ^ β1)) * ((p1 ^ α1) * (q1 ^ β1)) := by omega
        have hq1_qb : q1 ∣ q1 ^ β1 := by
          cases β1 with | zero => omega | succ b' => exact ⟨q1 ^ b', by rw [Nat.pow_succ, Nat.mul_comm]⟩
        apply hq1_not_pt
        rw [hpt_eq]
        exact Nat.dvd_trans hq1_qb ⟨(p1 ^ α1) * ((p1 ^ α1) * (q1 ^ β1)), by grind⟩
      · have hlt_MN : N < M := by dsimp [M, N]; omega
        omega
      · rw [hM, hN, ← nat_pow_two_mul p1 α1] at h2c_MN
        exact odd_prime_pow_sq_squeeze hp1 hp1_odd hα1 hY3 hY_odd (h2c_X.symm.trans h2c_MN.symm)
      · rw [hM, hN, ← nat_pow_two_mul p1 α1, Nat.add_comm] at h2c_MN
        exact odd_prime_pow_sq_squeeze hp1 hp1_odd hα1 hY3 hY_odd (h2c_X.symm.trans h2c_MN.symm)
    -- Prove both `p ∣ D` and `q ∣ D`
    have hp_D : p ∣ D := by
      by_contra hnot_p
      apply hrefute q p β α hq hp (fun h => hpq_ne h.symm) hq_odd hp_odd hβ1 hα
        (by rw [hb_eq, Nat.mul_comm])
      intro r hr hrD
      rcases hprime_b_cases r hr (hrad_sub r hr hrD) with hrp | ⟨_, hrq⟩
      · exfalso; rw [hrp] at hrD; exact hnot_p hrD
      · exact hrq
    have hq_D : q ∣ D := by
      by_contra hnot_q
      apply hrefute p q α β hp hq hpq_ne hp_odd hq_odd hα hβ1 hb_eq
      intro r hr hrD
      rcases hprime_b_cases r hr (hrad_sub r hr hrD) with hrp | ⟨_, hrq⟩
      · exact hrp
      · exfalso; rw [hrq] at hrD; exact hnot_q hrD
    intro r hr hrb
    rcases hprime_b_cases r hr hrb with hrp | ⟨_, hrq⟩
    · rw [hrp]; exact hp_D
    · rw [hrq]; exact hq_D

/-! ### Part 2: Split Gaussian Prime Factorization of `q^γ = u² + v²` and Composite `ω(c) = 2` -/

/-- If `q` is an odd prime and `u² + v² = q^γ` (`γ ≥ 1`, `u, v ≥ 1`, `gcd(u, v) = 1`),
    then `q` splits in `Z[i]` as `ofInt q = π * conj π` for a Gaussian prime `π` with
    `norm π = q`, `IsCoprimeG π (conj π)`, and `⟨u, v⟩ = ε * (π^γ)` for some unit `ε`. -/
theorem gaussian_split_prime_power_rep {q γ u v : Nat}
    (hq : IsNatPrime q) (hq_odd : q % 2 = 1) (hγ : 1 ≤ γ)
    (_hu1 : 1 ≤ u) (_hv1 : 1 ≤ v) (hcop_uv : Nat.Coprime u v)
    (heq : u * u + v * v = q ^ γ) :
    ∃ (π ε : GInt),
      PrimeG π ∧ PrimeG (conj π) ∧
      norm π = (q : Int) ∧
      π * conj π = ofInt (q : Int) ∧
      IsCoprimeG π (conj π) ∧
      IsUnitG ε ∧
      (⟨(u : Int), (v : Int)⟩ : GInt) = ε * (π ^ γ) := by
  have hq3 : 3 ≤ q := by have := hq.1; omega
  let z : GInt := ⟨(u : Int), (v : Int)⟩
  have hnorm_z : norm z = ((q ^ γ : Nat) : Int) := by
    have hcast := congrArg (fun x : Nat => (x : Int)) heq
    dsimp [z, norm]
    simpa using hcast
  have hqγ_ge3 : 3 ≤ q ^ γ := nat_pow_ge_three_of_ge3 hq3 γ hγ
  have hz_nz : z ≠ 0 := by
    intro h0; have : norm z = 0 := by rw [h0]; rfl
    omega
  have hz_nu : ¬IsUnitG z := by
    intro hu; have := (isUnitG_iff_norm_eq_one z).mp hu
    omega
  obtain ⟨π, hπ_prime, hπ_z⟩ := exists_primeG_dvd hz_nz hz_nu
  -- `π ∣₉ z ∣₉ z * conj z = (ofInt q)^γ`, so `π ∣₉ ofInt q`!
  have hπ_qγ : π ∣₉ ((ofInt (q : Int)) ^ γ) := by
    have hzz : z * conj z = (ofInt (q : Int)) ^ γ := by
      rw [mul_conj, hnorm_z, nat_cast_pow, ofInt_pow]
    rw [← hzz]; exact dvdG_mul_right (conj z) hπ_z
  have hπ_q : π ∣₉ ofInt (q : Int) := primeG_dvd_pow hπ_prime γ hπ_qγ
  -- Prove `norm π = q`: `norm π ≥ 2` divides `q * q`, and cannot equal `q * q` (else `ofInt q ∣₉ z`)!
  have hnπ_ge2 : 2 ≤ norm π := norm_ge_two_of_nonunit hπ_prime.1 hπ_prime.2.1
  have hnπ_dvd_q2 : (norm π).toNat ∣ q * q := by
    rcases norm_dvd_of_dvdG hπ_q with ⟨k, hk⟩
    rw [norm_ofInt] at hk
    have hk_pos : 0 ≤ k := by
      by_contra hlt
      have : norm π * k < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      have hq2_nn : 0 ≤ (q : Int) * (q : Int) := int_sq_nonneg (q : Int)
      omega
    refine ⟨k.toNat, ?_⟩
    have hcast : (((norm π).toNat * k.toNat : Nat) : Int) = ((q * q : Nat) : Int) := by
      simp [Int.toNat_of_nonneg (by omega : 0 ≤ norm π), Int.toNat_of_nonneg hk_pos]
      exact hk.symm
    omega
  have hnorm_π_eq : norm π = (q : Int) := by
    obtain ⟨r, hr, m0, hm0⟩ := exists_nat_prime_dvd (by omega : 2 ≤ (norm π).toNat)
    have hr_q2 : r ∣ q * q := Nat.dvd_trans ⟨m0, hm0⟩ hnπ_dvd_q2
    have hr_q : r ∣ q := by rcases nat_prime_dvd_mul hr hr_q2 with h | h <;> exact h
    have hr_eq_q : r = q := by
      rcases hq.2 r hr_q with h1 | heq
      · have := hr.1; omega
      · exact heq
    subst hr_eq_q
    by_cases hm0_1 : m0 = 1
    · subst hm0_1
      rw [Nat.mul_one] at hm0
      have : ((norm π).toNat : Int) = (r : Int) := by rw [hm0]
      rwa [Int.toNat_of_nonneg (by omega : 0 ≤ norm π)] at this
    · exfalso
      have hm0_pos : 0 < m0 := by
        by_contra h0
        have hz : m0 = 0 := by omega
        subst hz
        simp at hm0
        omega
      have hqq_dvd : r * m0 ∣ r * r := hm0 ▸ hnπ_dvd_q2
      rcases hqq_dvd with ⟨w, hw⟩
      have hm0_dvd_r : m0 ∣ r := ⟨w, by
        apply Nat.eq_of_mul_eq_mul_left (by have := hr.1; omega : 0 < r)
        calc r * r = (r * m0) * w := hw
        _ = r * (m0 * w) := Nat.mul_assoc r m0 w⟩
      have hm0_eq_r : m0 = r := by
        rcases hr.2 m0 hm0_dvd_r with h1 | heq
        · omega
        · exact heq
      subst m0
      have hnπ_r2 : norm π = (r : Int) * (r : Int) := by
        have : ((norm π).toNat : Int) = ((r * r : Nat) : Int) := by rw [hm0]
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ norm π)] at this
        simpa using this
      -- Since `π ∣₉ ofInt r` and `norm π = r² = norm (ofInt r)`, `ofInt r` and `π` are associates!
      rcases hπ_q with ⟨u0, hu0⟩
      have hnu0 : norm u0 = 1 := by
        have hn := congrArg GInt.norm hu0
        rw [norm_ofInt, norm_mul, hnπ_r2] at hn
        have hr2_pos : 0 < (r : Int) * (r : Int) := by
          have : 0 < (r : Int) := by have := hr.1; omega
          exact Int.mul_pos this this
        have : ((r : Int) * (r : Int)) * 1 = ((r : Int) * (r : Int)) * norm u0 := by omega
        exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
      have hu0_unit : IsUnitG u0 := (isUnitG_iff_norm_eq_one u0).mpr hnu0
      rcases hu0_unit with ⟨u0_inv, hu0_inv⟩
      have hr_dvd_π : ofInt (r : Int) ∣₉ π :=
        ⟨u0_inv, by rw [hu0, mul_assoc, hu0_inv, mul_one]⟩
      have hr_dvd_z : ofInt (r : Int) ∣₉ z := dvdG_trans hr_dvd_π hπ_z
      rcases hr_dvd_z with ⟨wz, hwz⟩
      have hr_u : r ∣ u := Int.ofNat_dvd.mp ⟨wz.re, by have := congrArg GInt.re hwz; simpa [z, ofInt] using this⟩
      have hr_v : r ∣ v := Int.ofNat_dvd.mp ⟨wz.im, by have := congrArg GInt.im hwz; simpa [z, ofInt] using this⟩
      have hrg : r ∣ Nat.gcd u v := Nat.dvd_gcd hr_u hr_v
      rw [hcop_uv] at hrg
      have := Nat.le_of_dvd (by decide) hrg; have := hr.1; omega
  have hπ_conj : π * conj π = ofInt (q : Int) := by
    rw [mul_conj, hnorm_π_eq]
  have hconj_prime : PrimeG (conj π) := by
    apply primeG_of_irreducibleG
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have : norm (conj π) = 0 := by rw [h0]; rfl
      rw [norm_conj, hnorm_π_eq] at this; omega
    · intro hu
      have := (isUnitG_iff_norm_eq_one (conj π)).mp hu
      rw [norm_conj, hnorm_π_eq] at this; omega
    · intro x y hxy
      have hn : norm x * norm y = (q : Int) := by
        rw [← norm_mul, ← hxy, norm_conj, hnorm_π_eq]
      by_cases hx1 : norm x = 1
      · exact .inl ((isUnitG_iff_norm_eq_one x).mpr hx1)
      · right
        have hx0 : 0 ≤ norm x := norm_nonneg x
        have hy0 : 0 ≤ norm y := norm_nonneg y
        have hx_pos : 1 ≤ norm x := by
          by_contra h0
          have hz0 : norm x = 0 := by omega
          rw [hz0] at hn; omega
        have hy_pos : 1 ≤ norm y := by
          by_contra h0
          have hz0 : norm y = 0 := by omega
          rw [hz0] at hn; omega
        have hx_dvd : (norm x).toNat ∣ q := by
          refine ⟨(norm y).toNat, ?_⟩
          have hcast : (((norm x).toNat * (norm y).toNat : Nat) : Int) = (q : Int) := by
            simp [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0, hn]
          omega
        rcases hq.2 (norm x).toNat hx_dvd with h1 | hq_eq
        · exfalso
          have : ((norm x).toNat : Int) = 1 := by rw [h1]; rfl
          rw [Int.toNat_of_nonneg hx0] at this; exact hx1 this
        · have hnx_q : norm x = (q : Int) := by
            have : ((norm x).toNat : Int) = (q : Int) := by rw [hq_eq]
            rwa [Int.toNat_of_nonneg hx0] at this
          rw [hnx_q] at hn
          have hny1 : norm y = 1 := by
            have : (q : Int) * norm y = (q : Int) * 1 := by omega
            exact Int.eq_of_mul_eq_mul_left (by omega) this
          exact (isUnitG_iff_norm_eq_one y).mpr hny1
  -- Prove `IsCoprimeG π (conj π)`: neither divides the other because `q` is an odd prime!
  have hcop_π_cπ : IsCoprimeG π (conj π) := by
    rw [isCoprimeG_iff_no_common_nonunit]
    intro d hd1 hd2
    by_contra hdnu
    have hd_pos : 2 ≤ norm d := norm_ge_two_of_nonunit
      (fun h0 => hπ_prime.1 (by rcases hd1 with ⟨w, hw⟩; rw [hw, h0, zero_mul])) hdnu
    rcases hd1 with ⟨w1, hw1⟩
    have hnd_dvd_q : (norm d).toNat ∣ q := by
      have hn := congrArg GInt.norm hw1
      rw [hnorm_π_eq, norm_mul] at hn
      have hw1_nn : 0 ≤ norm w1 := norm_nonneg w1
      refine ⟨(norm w1).toNat, ?_⟩
      have hcast : (((norm d).toNat * (norm w1).toNat : Nat) : Int) = (q : Int) := by
        simp [Int.toNat_of_nonneg (by omega : 0 ≤ norm d), Int.toNat_of_nonneg hw1_nn, hn.symm]
      omega
    have hnd_eq_q : norm d = (q : Int) := by
      rcases hq.2 (norm d).toNat hnd_dvd_q with h1 | heq
      · omega
      · have : ((norm d).toNat : Int) = (q : Int) := by rw [heq]
        rwa [Int.toNat_of_nonneg (by omega : 0 ≤ norm d)] at this
    have hnw1 : norm w1 = 1 := by
      have hn := congrArg GInt.norm hw1
      rw [hnorm_π_eq, norm_mul, hnd_eq_q] at hn
      have : (q : Int) * 1 = (q : Int) * norm w1 := by omega
      exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
    obtain ⟨w1_inv, hw1_inv⟩ : IsUnitG w1 := (isUnitG_iff_norm_eq_one w1).mpr hnw1
    have hπ_d : π ∣₉ d := ⟨w1_inv, by rw [hw1, mul_assoc, hw1_inv, mul_one]⟩
    obtain ⟨u0, hu0⟩ : π ∣₉ conj π := dvdG_trans hπ_d hd2
    have hnu0 : IsUnitG u0 := by
      rw [isUnitG_iff_norm_eq_one]
      have hn := congrArg GInt.norm hu0
      rw [norm_conj, norm_mul, hnorm_π_eq] at hn
      have : (q : Int) * 1 = (q : Int) * norm u0 := by omega
      exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
    -- Test the 4 units `u0 ∈ {1, -1, i, -i}` on `conj π = π * u0`!
    rcases unit_cases hnu0 with rfl | rfl | rfl | rfl
    · rw [mul_one] at hu0
      have him0 : π.im = 0 := by have := congrArg GInt.im hu0; simp at this; omega
      have hre_sq : π.re.natAbs * π.re.natAbs = q := by
        have hn : norm π = π.re * π.re := by unfold norm; simp [him0]
        have h1 := natAbs_sq_eq π.re
        omega
      rcases hq.2 π.re.natAbs ⟨π.re.natAbs, hre_sq.symm⟩ with h1 | hq_eq
      · rw [h1] at hre_sq; omega
      · rw [hq_eq] at hre_sq
        have : q * 1 < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
    · have hre0 : π.re = 0 := by have := congrArg GInt.re hu0; simp at this; omega
      have him_sq : π.im.natAbs * π.im.natAbs = q := by
        have hn : norm π = π.im * π.im := by unfold norm; simp [hre0]
        have h1 := natAbs_sq_eq π.im
        omega
      rcases hq.2 π.im.natAbs ⟨π.im.natAbs, him_sq.symm⟩ with h1 | hq_eq
      · rw [h1] at him_sq; omega
      · rw [hq_eq] at him_sq
        have : q * 1 < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
    · have hre_im : π.im = -π.re := by
        have := congrArg GInt.re hu0; simp [iu] at this; omega
      have h2sq : 2 * (π.re * π.re) = (q : Int) := by
        have hn := hnorm_π_eq; unfold norm at hn; rw [hre_im] at hn; grind
      have hq_ev : (q : Int) % 2 = 0 := by rw [← h2sq]; omega
      have hq_div : q = 2 * (q / 2) + 1 := by omega
      rw [hq_div] at hq_ev; simp at hq_ev
    · have hre_im : π.im = π.re := by
        have := congrArg GInt.re hu0; simp [iu] at this; omega
      have h2sq : 2 * (π.re * π.re) = (q : Int) := by
        have hn := hnorm_π_eq; unfold norm at hn; rw [hre_im] at hn; grind
      have hq_ev : (q : Int) % 2 = 0 := by rw [← h2sq]; omega
      have hq_div : q = 2 * (q / 2) + 1 := by omega
      rw [hq_div] at hq_ev; simp at hq_ev
  -- Finally, `z * conj z = (π^γ) * ((conj π)^γ)`, and `conj π` cannot divide `z`
  -- (since `π ∣₉ z` and `IsCoprimeG π (conj π)`, having `conj π ∣₉ z` would give
  -- `π * conj π = ofInt q ∣₉ z`, forcing `q ∣ gcd(u, v) = 1`)!
  have hnot_cπ_z : ¬(conj π ∣₉ z) := by
    intro hcπ_z
    rcases hπ_z with ⟨w, hw⟩
    have hcπ_w : conj π ∣₉ w :=
      euclid_dvdG (isCoprimeG_symm hcop_π_cπ) (hw ▸ hcπ_z)
    rcases hcπ_w with ⟨w2, hw2⟩
    have hq_z : ofInt (q : Int) ∣₉ z :=
      ⟨w2, by rw [hw, hw2, ← mul_assoc, hπ_conj]⟩
    rcases hq_z with ⟨wz, hwz⟩
    have hq_u : q ∣ u := Int.ofNat_dvd.mp ⟨wz.re, by have := congrArg GInt.re hwz; simpa [z, ofInt] using this⟩
    have hq_v : q ∣ v := Int.ofNat_dvd.mp ⟨wz.im, by have := congrArg GInt.im hwz; simpa [z, ofInt] using this⟩
    have hqg : q ∣ Nat.gcd u v := Nat.dvd_gcd hq_u hq_v
    rw [hcop_uv] at hqg
    have := Nat.le_of_dvd (by decide) hqg; omega
  -- Hence `IsCoprimeG ((conj π)^γ) z`, and since `((conj π)^γ) ∣₉ z * conj z`?
  -- Wait: `(π^γ) ∣₉ z * conj z`, and `IsCoprimeG (π^γ) (conj z)` (because if `d ∣₉ π^γ` and `d ∣₉ conj z`
  -- with `¬IsUnitG d`, a prime `p0 ∣₉ d` divides `π^γ ⟹ p0 ∣₉ π`, so `π` and `p0` are associates,
  -- giving `π ∣₉ conj z ⟹ conj π ∣₉ z`, contradiction)!
  have hcop_πγ_cz : IsCoprimeG (π ^ γ) (conj z) := by
    rw [isCoprimeG_iff_no_common_nonunit]
    intro d hd1 hd2
    by_contra hdnu
    have hd_nz : d ≠ 0 := fun h0 => hz_nz (by
      rcases hd2 with ⟨w, hw⟩
      have : conj (conj z) = conj (d * w) := congrArg GInt.conj hw
      rw [conj_conj, h0, zero_mul] at this; exact this)
    obtain ⟨p0, hp0, hp0_d⟩ := exists_primeG_dvd hd_nz hdnu
    have hp0_π : p0 ∣₉ π := primeG_dvd_pow hp0 γ (dvdG_trans hp0_d hd1)
    rcases hp0_π with ⟨u0, hu0⟩
    have hnp0 : 2 ≤ norm p0 := norm_ge_two_of_nonunit hp0.1 hp0.2.1
    have hnu0_1 : norm u0 = 1 := by
      have hn := congrArg GInt.norm hu0
      rw [hnorm_π_eq, norm_mul] at hn
      have hu0_nn : 0 ≤ norm u0 := norm_nonneg u0
      have hp0_dvd_q : (norm p0).toNat ∣ q := by
        refine ⟨(norm u0).toNat, ?_⟩
        have hcast : (((norm p0).toNat * (norm u0).toNat : Nat) : Int) = (q : Int) := by
          simp [Int.toNat_of_nonneg (by omega : 0 ≤ norm p0), Int.toNat_of_nonneg hu0_nn, hn.symm]
        omega
      rcases hq.2 (norm p0).toNat hp0_dvd_q with h1 | hq_eq
      · omega
      · have hnp0_q : norm p0 = (q : Int) := by
          have : ((norm p0).toNat : Int) = (q : Int) := by rw [hq_eq]
          rwa [Int.toNat_of_nonneg (by omega : 0 ≤ norm p0)] at this
        rw [hnp0_q] at hn
        have : (q : Int) * 1 = (q : Int) * norm u0 := by omega
        exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
    obtain ⟨u0_inv, hu0_inv⟩ : IsUnitG u0 := (isUnitG_iff_norm_eq_one u0).mpr hnu0_1
    have hπ_p0 : π ∣₉ p0 := ⟨u0_inv, by rw [hu0, mul_assoc, hu0_inv, mul_one]⟩
    have hπ_cz : π ∣₉ conj z := dvdG_trans hπ_p0 (dvdG_trans hp0_d hd2)
    rcases hπ_cz with ⟨w, hw⟩
    have hcπ_z : conj π ∣₉ z := ⟨conj w, by
      have h1 := congrArg GInt.conj hw
      rwa [conj_conj, conj_mul] at h1⟩
    exact hnot_cπ_z hcπ_z
  have hπγ_zz : (π ^ γ) ∣₉ (conj z * z) := by
    refine ⟨(conj π) ^ γ, ?_⟩
    rw [conj_mul_self, hnorm_z, nat_cast_pow, ofInt_pow, ← hπ_conj, mul_pow]
  obtain ⟨ε, hε_eq⟩ := euclid_dvdG hcop_πγ_cz hπγ_zz
  have hε_unit : IsUnitG ε := by
    rw [isUnitG_iff_norm_eq_one]
    have hn := congrArg GInt.norm hε_eq
    rw [hnorm_z, norm_mul, norm_pow, hnorm_π_eq, nat_cast_pow] at hn
    have hqγ_pos : 0 < (q : Int) ^ γ := int_pow_pos (by omega) γ
    have : ((q : Int) ^ γ) * 1 = ((q : Int) ^ γ) * norm ε := by omega
    exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
  exact ⟨π, ε, hπ_prime, hconj_prime, hnorm_π_eq, hπ_conj, hcop_π_cπ, hε_unit,
         by show z = ε * (π ^ γ); rw [hε_eq, mul_comm]⟩

/-- Given a Gaussian prime `π` with `π * conj π = ofInt q` (`q` odd prime, `IsCoprimeG π (conj π)`),
    any `z ∈ Z[i]` with `gcd(|z.re|, |z.im|) = 1` such that `((ofInt q)^γ) ∣₉ (z * conj z)`
    cannot be divisible by *both* `π` and `conj π`, hence satisfies `(π^γ) ∣₉ z` or `((conj π)^γ) ∣₉ z`. -/
theorem gaussian_split_factor_choice {π z : GInt} {q γ : Nat}
    (hq : IsNatPrime q) (hπ_prime : PrimeG π) (_hcπ_prime : PrimeG (conj π))
    (hnorm_π : norm π = (q : Int)) (hπ_conj : π * conj π = ofInt (q : Int))
    (hcop_π : IsCoprimeG π (conj π)) (hγ : 1 ≤ γ)
    (hcop_z : Nat.Coprime z.re.natAbs z.im.natAbs)
    (hdvd_zz : ((ofInt (q : Int)) ^ γ) ∣₉ (z * conj z)) :
    ((π ^ γ) ∣₉ z) ∨ (((conj π) ^ γ) ∣₉ z) := by
  have hnot_both : ¬((π ∣₉ z) ∧ (conj π ∣₉ z)) := by
    rintro ⟨⟨w, hw⟩, hcπ_z⟩
    have hcπ_w : conj π ∣₉ w := euclid_dvdG (isCoprimeG_symm hcop_π) (hw ▸ hcπ_z)
    rcases hcπ_w with ⟨w2, hw2⟩
    have hq_z : ofInt (q : Int) ∣₉ z := ⟨w2, by rw [hw, hw2, ← mul_assoc, hπ_conj]⟩
    rcases hq_z with ⟨wz, hwz⟩
    have hq_re : q ∣ z.re.natAbs := by
      have : (q : Int) ∣ z.re := ⟨wz.re, by have := congrArg GInt.re hwz; simpa [ofInt] using this⟩
      rcases this with ⟨k, hk⟩
      refine ⟨k.natAbs, ?_⟩
      rw [hk, Int.natAbs_mul]; rfl
    have hq_im : q ∣ z.im.natAbs := by
      have : (q : Int) ∣ z.im := ⟨wz.im, by have := congrArg GInt.im hwz; simpa [ofInt] using this⟩
      rcases this with ⟨k, hk⟩
      refine ⟨k.natAbs, ?_⟩
      rw [hk, Int.natAbs_mul]; rfl
    have hqg : q ∣ Nat.gcd z.re.natAbs z.im.natAbs := Nat.dvd_gcd hq_re hq_im
    rw [hcop_z] at hqg
    have := Nat.le_of_dvd (by decide) hqg; have := hq.1; omega
  -- Note `π ∣₉ (ofInt q)^γ ∣₉ z * conj z`, so `π ∣₉ z` or `π ∣₉ conj z` (`⟺ conj π ∣₉ z`)!
  have hπ_zz : π ∣₉ (z * conj z) := by
    have hπ_qγ : π ∣₉ ((ofInt (q : Int)) ^ γ) := by
      cases γ with
      | zero => omega
      | succ g' =>
        rw [pow_succ, ← hπ_conj]
        exact ⟨((ofInt (q : Int)) ^ g') * conj π, by apply GInt.ext <;> simp <;> grind⟩
    exact dvdG_trans hπ_qγ hdvd_zz
  have hz_nz : z ≠ 0 := by
    intro h0
    rw [h0] at hcop_z
    have : Nat.gcd 0 0 = 1 := hcop_z
    nomatch this
  rcases hπ_prime.2.2 z (conj z) hπ_zz with hπ_z | hπ_cz
  · left
    have hnot_cπ_z : ¬(conj π ∣₉ z) := fun h => hnot_both ⟨hπ_z, h⟩
    have hcop_πγ_cz : IsCoprimeG (π ^ γ) (conj z) := by
      rw [isCoprimeG_iff_no_common_nonunit]
      intro d hd1 hd2
      by_contra hdnu
      have hd_nz : d ≠ 0 := fun h0 => hz_nz (by
        rcases hd2 with ⟨w, hw⟩
        have := congrArg GInt.conj hw
        rw [conj_conj, h0, zero_mul] at this; exact this)
      obtain ⟨p0, hp0, hp0_d⟩ := exists_primeG_dvd hd_nz hdnu
      obtain ⟨u0, hu0⟩ : p0 ∣₉ π := primeG_dvd_pow hp0 γ (dvdG_trans hp0_d hd1)
      have hnp0 : 2 ≤ norm p0 := norm_ge_two_of_nonunit hp0.1 hp0.2.1
      have hnu0_1 : norm u0 = 1 := by
        have hn := congrArg GInt.norm hu0
        rw [hnorm_π, norm_mul] at hn
        have hu0_nn : 0 ≤ norm u0 := norm_nonneg u0
        have hp0_dvd_q : (norm p0).toNat ∣ q := by
          refine ⟨(norm u0).toNat, ?_⟩
          have hcast : (((norm p0).toNat * (norm u0).toNat : Nat) : Int) = (q : Int) := by
            simp [Int.toNat_of_nonneg (by omega : 0 ≤ norm p0), Int.toNat_of_nonneg hu0_nn, hn.symm]
          omega
        rcases hq.2 (norm p0).toNat hp0_dvd_q with h1 | hq_eq
        · omega
        · have hnp0_q : norm p0 = (q : Int) := by
            have : ((norm p0).toNat : Int) = (q : Int) := by rw [hq_eq]
            rwa [Int.toNat_of_nonneg (by omega : 0 ≤ norm p0)] at this
          rw [hnp0_q] at hn
          have : (q : Int) * 1 = (q : Int) * norm u0 := by omega
          exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
      obtain ⟨u0_inv, hu0_inv⟩ : IsUnitG u0 := (isUnitG_iff_norm_eq_one u0).mpr hnu0_1
      have hπ_p0 : π ∣₉ p0 := ⟨u0_inv, by rw [hu0, mul_assoc, hu0_inv, mul_one]⟩
      obtain ⟨w, hw⟩ : π ∣₉ conj z := dvdG_trans hπ_p0 (dvdG_trans hp0_d hd2)
      exact hnot_cπ_z ⟨conj w, by have h1 := congrArg GInt.conj hw; rwa [conj_conj, conj_mul] at h1⟩
    have hπγ_zz : (π ^ γ) ∣₉ (conj z * z) := by
      have hdvd' := hdvd_zz
      rw [← hπ_conj, mul_pow, mul_comm z (conj z)] at hdvd'
      exact dvdG_trans ⟨(conj π) ^ γ, rfl⟩ hdvd'
    exact euclid_dvdG hcop_πγ_cz hπγ_zz
  · right
    have hcπ_z : conj π ∣₉ z := by
      rcases hπ_cz with ⟨w, hw⟩
      exact ⟨conj w, by have h1 := congrArg GInt.conj hw; rwa [conj_conj, conj_mul] at h1⟩
    have hnot_π_z : ¬(π ∣₉ z) := fun h => hnot_both ⟨h, hcπ_z⟩
    have hcop_cπγ_cz : IsCoprimeG ((conj π) ^ γ) (conj z) := by
      rw [isCoprimeG_iff_no_common_nonunit]
      intro d hd1 hd2
      by_contra hdnu
      have hd_nz : d ≠ 0 := fun h0 => hz_nz (by
        rcases hd2 with ⟨w, hw⟩
        have := congrArg GInt.conj hw
        rw [conj_conj, h0, zero_mul] at this; exact this)
      obtain ⟨p0, hp0, hp0_d⟩ := exists_primeG_dvd hd_nz hdnu
      obtain ⟨u0, hu0⟩ : p0 ∣₉ conj π := primeG_dvd_pow hp0 γ (dvdG_trans hp0_d hd1)
      have hnp0 : 2 ≤ norm p0 := norm_ge_two_of_nonunit hp0.1 hp0.2.1
      have hnu0_1 : norm u0 = 1 := by
        have hn := congrArg GInt.norm hu0
        rw [norm_conj, hnorm_π, norm_mul] at hn
        have hu0_nn : 0 ≤ norm u0 := norm_nonneg u0
        have hp0_dvd_q : (norm p0).toNat ∣ q := by
          refine ⟨(norm u0).toNat, ?_⟩
          have hcast : (((norm p0).toNat * (norm u0).toNat : Nat) : Int) = (q : Int) := by
            simp [Int.toNat_of_nonneg (by omega : 0 ≤ norm p0), Int.toNat_of_nonneg hu0_nn, hn.symm]
          omega
        rcases hq.2 (norm p0).toNat hp0_dvd_q with h1 | hq_eq
        · omega
        · have hnp0_q : norm p0 = (q : Int) := by
            have : ((norm p0).toNat : Int) = (q : Int) := by rw [hq_eq]
            rwa [Int.toNat_of_nonneg (by omega : 0 ≤ norm p0)] at this
          rw [hnp0_q] at hn
          have : (q : Int) * 1 = (q : Int) * norm u0 := by omega
          exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
      obtain ⟨u0_inv, hu0_inv⟩ : IsUnitG u0 := (isUnitG_iff_norm_eq_one u0).mpr hnu0_1
      have hcπ_p0 : conj π ∣₉ p0 := ⟨u0_inv, by rw [hu0, mul_assoc, hu0_inv, mul_one]⟩
      obtain ⟨w, hw⟩ : conj π ∣₉ conj z := dvdG_trans hcπ_p0 (dvdG_trans hp0_d hd2)
      exact hnot_π_z ⟨conj w, by have h1 := congrArg GInt.conj hw; rwa [conj_conj, conj_mul, conj_conj] at h1⟩
    have hcπγ_zz : ((conj π) ^ γ) ∣₉ (conj z * z) := by
      have hdvd' := hdvd_zz
      rw [← hπ_conj, mul_pow, mul_comm z (conj z)] at hdvd'
      exact dvdG_trans ⟨π ^ γ, mul_comm _ _⟩ hdvd'
    exact euclid_dvdG hcop_cπγ_cz hcπγ_zz

/-- Unit square absorption on real parts: if `z = u * w` with `IsUnitG u`,
    then `((z^2).re).natAbs = ((w^2).re).natAbs`. -/
theorem unit_mul_sq_re_natAbs {z u w : GInt} (hu : IsUnitG u) (heq : z = u * w) :
    ((z ^ (2 : Nat)).re).natAbs = ((w ^ (2 : Nat)).re).natAbs := by
  rw [heq, pow_two, pow_two]
  rcases unit_cases hu with rfl | rfl | rfl | rfl
  · rw [one_mul]
  · have : ((-1 : GInt) * w) * ((-1 : GInt) * w) = w * w := by apply GInt.ext <;> simp <;> grind
    rw [this]
  · have : ((iu * w) * (iu * w)).re = -((w * w).re) := by simp [iu]; grind
    rw [this, Int.natAbs_neg]
  · have : (((-iu) * w) * ((-iu) * w)).re = -((w * w).re) := by simp [iu]; grind
    rw [this, Int.natAbs_neg]

/-- **Unconditional Uniqueness & Radical Non-Degeneracy for Prime-Power Hypotenuse `c = q^γ`**:
    Every primitive representation `c₀² + d₀² = q^γ` (`1 ≤ d₀ < c₀`, `gcd(c₀, d₀) = 1`)
    has `c₀² - d₀² = b`, whence `RadicalNonDegenerate b c` holds unconditionally for
    arbitrary `ω(b)`! -/
theorem radical_nondegenerate_prime_power_hypotenuse {a b c q γ : Nat}
    (hppt : IsPrimitivePythagorean a b c)
    (hq : IsNatPrime q) (hγ : 1 ≤ γ) (hc_eq : c = q ^ γ) :
    RadicalNonDegenerate b c := by
  obtain ⟨_, hc_odd, _, _, m, n, hn1, hnm, hcop_mn, _, _, hb_mn, hc_mn⟩ :=
    primitive_pythagorean_param hppt
  have hq_odd : q % 2 = 1 := by
    have hq_c : q ∣ c := by
      rw [hc_eq]
      cases γ with | zero => omega | succ g' => exact ⟨q ^ g', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    rcases hq_c with ⟨k, hk⟩
    rw [hk, Nat.mul_mod] at hc_odd
    by_contra hev
    have h0 : q % 2 = 0 := by omega
    rw [h0] at hc_odd
    omega
  obtain ⟨π, ε0, hπ_prime, hcπ_prime, hnorm_π, hπ_conj, hcop_π, hε0_unit, hm_eq⟩ :=
    gaussian_split_prime_power_rep hq hq_odd hγ (by omega : 1 ≤ m) hn1 hcop_mn (hc_mn.symm.trans hc_eq)
  intro c0 d0 hd0_1 hd0_lt hcop_cd hcd_sq _
  let z : GInt := ⟨(c0 : Int), (d0 : Int)⟩
  have hnorm_z : norm z = ((q ^ γ : Nat) : Int) := by
    have hcast := congrArg (fun x : Nat => (x : Int)) (hcd_sq.trans hc_eq)
    dsimp [z, norm]
    simpa using hcast
  have hdvd_zz : ((ofInt (q : Int)) ^ γ) ∣₉ (z * conj z) := by
    refine ⟨1, ?_⟩
    rw [mul_one, mul_conj, hnorm_z, nat_cast_pow, ofInt_pow]
  have hcop_z : Nat.Coprime z.re.natAbs z.im.natAbs := hcop_cd
  have hchoice := gaussian_split_factor_choice hq hπ_prime hcπ_prime hnorm_π hπ_conj hcop_π hγ hcop_z hdvd_zz
  -- Compare `(z^2).re.natAbs = c0² - d0²` with `(⟨m, n⟩^2).re.natAbs = m² - n² = b`!
  have hz_re_abs : ((z ^ (2 : Nat)).re).natAbs = c0 * c0 - d0 * d0 := by
    have hd_le_c : d0 * d0 ≤ c0 * c0 := Nat.mul_le_mul (by omega) (by omega)
    have hdiff : (c0 : Int) * (c0 : Int) - (d0 : Int) * (d0 : Int) =
        ((c0 * c0 - d0 * d0 : Nat) : Int) := by
      have hsub : c0 * c0 = (c0 * c0 - d0 * d0) + d0 * d0 := by omega
      have hcast := congrArg (fun x : Nat => (x : Int)) hsub
      simp at hcast
      omega
    have hre : (z ^ (2 : Nat)).re = ((c0 * c0 - d0 * d0 : Nat) : Int) := by
      simp [z]; grind
    rw [hre]; rfl
  have hm_re_abs : (((⟨(m : Int), (n : Int)⟩ : GInt) ^ (2 : Nat)).re).natAbs = b := by
    have hn_le_m : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have hdiff : (m : Int) * (m : Int) - (n : Int) * (n : Int) =
        ((m * m - n * n : Nat) : Int) := by
      have hsub : m * m = (m * m - n * n) + n * n := by omega
      have hcast := congrArg (fun x : Nat => (x : Int)) hsub
      simp at hcast
      omega
    have hre : (((⟨(m : Int), (n : Int)⟩ : GInt) ^ (2 : Nat)).re) = (b : Int) := by
      rw [hb_mn]; simp; grind
    rw [hre]; rfl
  have hπγ_abs : (((π ^ γ) ^ (2 : Nat)).re).natAbs = b := by
    have := unit_mul_sq_re_natAbs hε0_unit hm_eq
    rw [hm_re_abs] at this
    exact this.symm
  have hD_eq_b : c0 * c0 - d0 * d0 = b := by
    rcases hchoice with ⟨u1, hu1⟩ | ⟨u2, hu2⟩
    · have hnu1 : IsUnitG u1 := by
        rw [isUnitG_iff_norm_eq_one]
        have hn := congrArg GInt.norm hu1
        rw [hnorm_z, norm_mul, norm_pow, hnorm_π, nat_cast_pow] at hn
        have hpos : 0 < (q : Int) ^ γ := int_pow_pos (by have := hq.1; omega) γ
        have : ((q : Int) ^ γ) * 1 = ((q : Int) ^ γ) * norm u1 := by omega
        exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
      have heq_abs := unit_mul_sq_re_natAbs hnu1 (hu1.trans (mul_comm _ _))
      rw [hz_re_abs, hπγ_abs] at heq_abs
      exact heq_abs
    · have hnu2 : IsUnitG u2 := by
        rw [isUnitG_iff_norm_eq_one]
        have hn := congrArg GInt.norm hu2
        rw [hnorm_z, norm_mul, norm_pow, norm_conj, hnorm_π, nat_cast_pow] at hn
        have hpos : 0 < (q : Int) ^ γ := int_pow_pos (by have := hq.1; omega) γ
        have : ((q : Int) ^ γ) * 1 = ((q : Int) ^ γ) * norm u2 := by omega
        exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
      have heq_abs := unit_mul_sq_re_natAbs hnu2 (hu2.trans (mul_comm _ _))
      have hcπ_re : ((((conj π) ^ γ) ^ (2 : Nat)).re).natAbs = (((π ^ γ) ^ (2 : Nat)).re).natAbs := by
        rw [← conj_pow, ← conj_pow]; rfl
      rw [hz_re_abs, hcπ_re, hπγ_abs] at heq_abs
      exact heq_abs
  rw [hD_eq_b]
  intro p _ hpb; exact hpb

/-- **Unconditional Radical Non-Degeneracy for Composite Two-Prime-Power Hypotenuse `ω(c) = 2`
    with Unbounded `ω(b)` (Theorem 1.3 Part 1)**:
    Let `q₁ ≠ q₂` be odd primes, `u₁² + v₁² = q₁^{γ₁}` (`1 ≤ v₁ < u₁`, `gcd(u₁, v₁) = 1`, `γ₁ ≥ 1`),
    `u₂² + v₂² = q₂^{γ₂}` (`1 ≤ v₂ < u₂`, `gcd(u₂, v₂) = 1`, `γ₂ ≥ 1`), with
    `A₁ = u₁² - v₁²`, `B₁ = 2 u₁ v₁`, `A₂ = u₂² - v₂²`, `B₂ = 2 u₂ v₂`,
    `b = |A₁ A₂ - B₁ B₂|`, `c = q₁^{γ₁} * q₂^{γ₂}`, and cross-leg coprimality
    `gcd(A₁, u₂ v₂) = 1` and `gcd(A₂, u₁ v₁) = 1`.
    Then `RadicalNonDegenerate b c` holds unconditionally for *arbitrary* `ω(b)`! -/
theorem radical_nondegenerate_two_prime_power_hypotenuse
    {q1 q2 γ1 γ2 u1 v1 u2 v2 b c : Nat}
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
    (hc_def : c = (q1 ^ γ1) * (q2 ^ γ2)) :
    RadicalNonDegenerate b c := by
  let A1 := u1 * u1 - v1 * v1
  let B1 := 2 * u1 * v1
  let A2 := u2 * u2 - v2 * v2
  let B2 := 2 * u2 * v2
  let bp := A1 * A2 + B1 * B2
  have hA1_pos : 1 ≤ A1 := by
    dsimp [A1]; have := Nat.mul_lt_mul_of_lt_of_lt hvu1 hvu1; omega
  have hA2_pos : 1 ≤ A2 := by
    dsimp [A2]; have := Nat.mul_lt_mul_of_lt_of_lt hvu2 hvu2; omega
  have hbp_ge3 : 3 ≤ bp := by
    dsimp [bp, B1, B2]
    have h1 : 1 ≤ A1 * A2 := Nat.mul_le_mul hA1_pos hA2_pos
    have h2 : 1 ≤ u1 * v1 := Nat.mul_le_mul (by omega : 1 ≤ u1) hv1
    have h3 : 1 ≤ u2 * v2 := Nat.mul_le_mul (by omega : 1 ≤ u2) hv2
    have h4 : 4 ≤ (2 * u1 * v1) * (2 * u2 * v2) := by
      have : 2 ≤ 2 * (u1 * v1) := by omega
      have : 2 ≤ 2 * (u2 * v2) := by omega
      have hmul := Nat.mul_le_mul ‹2 ≤ 2 * (u1 * v1)› ‹2 ≤ 2 * (u2 * v2)›
      grind
    omega
  -- Prove `b` and `bp` are odd and coprime (`Nat.Coprime b bp`)!
  have hA1_odd : A1 % 2 = 1 := by
    have hadd : A1 + 2 * (v1 * v1) = q1 ^ γ1 := by
      dsimp [A1]
      have : v1 * v1 ≤ u1 * u1 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hq1γ_odd : (q1 ^ γ1) % 2 = 1 := nat_odd_pow hq1_odd γ1
    omega
  have hA2_odd : A2 % 2 = 1 := by
    have hadd : A2 + 2 * (v2 * v2) = q2 ^ γ2 := by
      dsimp [A2]
      have : v2 * v2 ≤ u2 * u2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hq2γ_odd : (q2 ^ γ2) % 2 = 1 := nat_odd_pow hq2_odd γ2
    omega
  have hbp_odd : bp % 2 = 1 := by
    dsimp [bp, B1, B2]
    have hAA : (A1 * A2) % 2 = 1 := by rw [Nat.mul_mod, hA1_odd, hA2_odd]
    have hBB : ((2 * u1 * v1) * (2 * u2 * v2)) % 2 = 0 := by
      have : (2 * u1 * v1) * (2 * u2 * v2) = 2 * (u1 * v1 * (2 * u2 * v2)) := by grind
      rw [this]; omega
    omega
  have hcop_A1B1 : Nat.Coprime A1 (u1 * v1) := by
    apply nat_coprime_of_no_common_div
    intro d hdA hd_uv
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      obtain ⟨p, hp, hpd⟩ := exists_nat_prime_dvd (by have := Nat.pos_of_dvd_of_pos hdA hA1_pos; omega : 2 ≤ d)
      have hpA : p ∣ A1 := Nat.dvd_trans hpd hdA
      have hp_uv : p ∣ u1 * v1 := Nat.dvd_trans hpd hd_uv
      have hv_le_u : v1 * v1 ≤ u1 * u1 := Nat.mul_le_mul (by omega) (by omega)
      rcases nat_prime_dvd_mul hp hp_uv with hpu | hpv
      · have hpv2 : p ∣ v1 * v1 := by
          have : v1 * v1 = u1 * u1 - A1 := by dsimp [A1]; omega
          rw [this]; exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hpu u1) hpA
        have hpv : p ∣ v1 := by rcases nat_prime_dvd_mul hp hpv2 with h | h <;> exact h
        have hpg : p ∣ Nat.gcd u1 v1 := Nat.dvd_gcd hpu hpv
        rw [hcop1] at hpg
        have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
      · have hpu2 : p ∣ u1 * u1 := by
          have : u1 * u1 = A1 + v1 * v1 := by dsimp [A1]; omega
          rw [this]; exact Nat.dvd_add hpA (Nat.dvd_mul_right_of_dvd hpv v1)
        have hpu : p ∣ u1 := by rcases nat_prime_dvd_mul hp hpu2 with h | h <;> exact h
        have hpg : p ∣ Nat.gcd u1 v1 := Nat.dvd_gcd hpu hpv
        rw [hcop1] at hpg
        have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  have hcop_A2B2 : Nat.Coprime A2 (u2 * v2) := by
    apply nat_coprime_of_no_common_div
    intro d hdA hd_uv
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      obtain ⟨p, hp, hpd⟩ := exists_nat_prime_dvd (by have := Nat.pos_of_dvd_of_pos hdA hA2_pos; omega : 2 ≤ d)
      have hpA : p ∣ A2 := Nat.dvd_trans hpd hdA
      have hp_uv : p ∣ u2 * v2 := Nat.dvd_trans hpd hd_uv
      have hv_le_u : v2 * v2 ≤ u2 * u2 := Nat.mul_le_mul (by omega) (by omega)
      rcases nat_prime_dvd_mul hp hp_uv with hpu | hpv
      · have hpv2 : p ∣ v2 * v2 := by
          have : v2 * v2 = u2 * u2 - A2 := by dsimp [A2]; omega
          rw [this]; exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hpu u2) hpA
        have hpv : p ∣ v2 := by rcases nat_prime_dvd_mul hp hpv2 with h | h <;> exact h
        have hpg : p ∣ Nat.gcd u2 v2 := Nat.dvd_gcd hpu hpv
        rw [hcop2] at hpg
        have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
      · have hpu2 : p ∣ u2 * u2 := by
          have : u2 * u2 = A2 + v2 * v2 := by dsimp [A2]; omega
          rw [this]; exact Nat.dvd_add hpA (Nat.dvd_mul_right_of_dvd hpv v2)
        have hpu : p ∣ u2 := by rcases nat_prime_dvd_mul hp hpu2 with h | h <;> exact h
        have hpg : p ∣ Nat.gcd u2 v2 := Nat.dvd_gcd hpu hpv
        rw [hcop2] at hpg
        have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  have hcop_b_bp : Nat.Coprime b bp := by
    apply nat_coprime_of_no_common_div
    intro d hdb hdbp
    by_cases hd1 : d = 1
    · exact hd1
    · exfalso
      obtain ⟨p, hp, hpd⟩ := exists_nat_prime_dvd (by have := Nat.pos_of_dvd_of_pos hdbp (by omega : 0 < bp); omega : 2 ≤ d)
      have hpb : p ∣ b := Nat.dvd_trans hpd hdb
      have hpbp : p ∣ bp := Nat.dvd_trans hpd hdbp
      have hp_odd : p % 2 = 1 := by
        rcases hpbp with ⟨k, hk⟩
        rw [hk, Nat.mul_mod] at hbp_odd
        by_contra hev
        have h0 : p % 2 = 0 := by omega
        rw [h0] at hbp_odd
        omega
      have hp_not2 : ¬(p ∣ 2) := by
        intro h2; have := Nat.le_of_dvd (by decide) h2; have := hp.1; omega
      -- In `Int`, `p` divides `bp ± (A1*A2 - B1*B2)`, i.e. `2 * A1 * A2` and `2 * B1 * B2`!
      let diff_int : Int := (A1 : Int) * (A2 : Int) - (B1 : Int) * (B2 : Int)
      have hb_abs : diff_int.natAbs = b := by
        dsimp [diff_int, A1, B1, A2, B2]; exact hb_def.symm
      have hp_diff : (p : Int) ∣ diff_int := by
        rcases Int.natAbs_eq diff_int with h1 | h1
        · rw [h1, hb_abs]; exact Int.ofNat_dvd.mpr hpb
        · rw [h1, hb_abs]
          rcases Int.ofNat_dvd.mpr hpb with ⟨w, hw⟩; exact ⟨-w, by grind⟩
      have hp_bp_int : (p : Int) ∣ ((A1 : Int) * (A2 : Int) + (B1 : Int) * (B2 : Int)) := by
        have hcast : (A1 : Int) * (A2 : Int) + (B1 : Int) * (B2 : Int) = (bp : Int) := by
          simp [bp]
        rw [hcast]; exact Int.ofNat_dvd.mpr hpbp
      have hp_2AA : p ∣ 2 * (A1 * A2) := by
        apply Int.ofNat_dvd.mp
        rcases hp_bp_int with ⟨q_1, hq_1⟩
        rcases hp_diff with ⟨q_2, hq_2⟩
        dsimp [diff_int] at hq_2
        have hcast : (((2 * (A1 * A2) : Nat) : Int)) = 2 * ((A1 : Int) * (A2 : Int)) := by simp
        rw [hcast]
        exact ⟨q_1 + q_2, by grind⟩
      have hp_8uv : p ∣ 8 * ((u1 * v1) * (u2 * v2)) := by
        apply Int.ofNat_dvd.mp
        rcases hp_bp_int with ⟨q_1, hq_1⟩
        rcases hp_diff with ⟨q_2, hq_2⟩
        dsimp [diff_int] at hq_2
        have hcast : (((8 * ((u1 * v1) * (u2 * v2)) : Nat) : Int)) = 2 * ((B1 : Int) * (B2 : Int)) := by
          simp [B1, B2]; grind
        rw [hcast]
        exact ⟨q_1 - q_2, by grind⟩
      have hp_AA : p ∣ A1 * A2 := by
        rcases nat_prime_dvd_mul hp hp_2AA with h2 | hAA
        · exact absurd h2 hp_not2
        · exact hAA
      have hp_uv : p ∣ (u1 * v1) * (u2 * v2) := by
        have h8 : (8 : Nat) = 2 ^ (3 : Nat) := rfl
        rcases nat_prime_dvd_mul hp hp_8uv with h8d | huv
        · exfalso; exact hp_not2 (nat_prime_dvd_pow hp 3 (h8 ▸ h8d))
        · exact huv
      rcases nat_prime_dvd_mul hp hp_AA with hpA1 | hpA2 <;>
        rcases nat_prime_dvd_mul hp hp_uv with hpuv1 | hpuv2
      · have hpg := Nat.dvd_gcd hpA1 hpuv1; rw [hcop_A1B1] at hpg
        have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
      · have hpg := Nat.dvd_gcd hpA1 hpuv2; rw [hcross1] at hpg
        have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
      · have hpg := Nat.dvd_gcd hpA2 hpuv1; rw [hcross2] at hpg
        have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
      · have hpg := Nat.dvd_gcd hpA2 hpuv2; rw [hcop_A2B2] at hpg
        have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  -- Split `q1^γ1` and `q2^γ2` in `Z[i]` via `gaussian_split_prime_power_rep`!
  obtain ⟨π1, ε1, hπ1_p, hcπ1_p, hnπ1, hπ1_c, hcop_π1, hε1_u, hw1_eq⟩ :=
    gaussian_split_prime_power_rep hq1 hq1_odd hγ1 (by omega) hv1 hcop1 hsq1
  obtain ⟨π2, ε2, hπ2_p, hcπ2_p, hnπ2, hπ2_c, hcop_π2, hε2_u, hw2_eq⟩ :=
    gaussian_split_prime_power_rep hq2 hq2_odd hγ2 (by omega) hv2 hcop2 hsq2
  -- Furthermore `π1^γ1` and `(conj π1)^γ1` are coprime to `π2^γ2` and `(conj π2)^γ2` because `q1 ≠ q2`!
  have hcop_q1_q2_gint : ∀ (x1 x2 : GInt),
      norm x1 = ((q1 ^ γ1 : Nat) : Int) → norm x2 = ((q2 ^ γ2 : Nat) : Int) →
      IsCoprimeG x1 x2 := by
    intro x1 x2 hnx1 hnx2
    rw [isCoprimeG_iff_no_common_nonunit]
    intro d hd1 hd2
    by_contra hdnu
    have hnd_ge2 : 2 ≤ norm d := norm_ge_two_of_nonunit
      (fun h0 => by
        rcases hd1 with ⟨w, hw⟩
        have : norm x1 = 0 := by rw [hw, h0, zero_mul]; rfl
        have hq1_pos : 0 < (q1 : Int) ^ γ1 := int_pow_pos (by have := hq1.1; omega) γ1
        rw [nat_cast_pow] at hnx1; omega) hdnu
    obtain ⟨r, hr, hrr⟩ := exists_nat_prime_dvd (by omega : 2 ≤ (norm d).toNat)
    have hr_q1γ : r ∣ q1 ^ γ1 := by
      rcases norm_dvd_of_dvdG hd1 with ⟨k, hk⟩
      rw [hnx1] at hk
      have hk_nn : 0 ≤ k := by
        by_contra hlt
        have : norm d * k < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
        omega
      have hnd_q1 : (norm d).toNat ∣ q1 ^ γ1 := ⟨k.toNat, by
        have hcast : (((norm d).toNat * k.toNat : Nat) : Int) = ((q1 ^ γ1 : Nat) : Int) := by
          simp [Int.toNat_of_nonneg (by omega : 0 ≤ norm d), Int.toNat_of_nonneg hk_nn, hk.symm]
        omega⟩
      exact Nat.dvd_trans hrr hnd_q1
    have hr_q2γ : r ∣ q2 ^ γ2 := by
      rcases norm_dvd_of_dvdG hd2 with ⟨k, hk⟩
      rw [hnx2] at hk
      have hk_nn : 0 ≤ k := by
        by_contra hlt
        have : norm d * k < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
        omega
      have hnd_q2 : (norm d).toNat ∣ q2 ^ γ2 := ⟨k.toNat, by
        have hcast : (((norm d).toNat * k.toNat : Nat) : Int) = ((q2 ^ γ2 : Nat) : Int) := by
          simp [Int.toNat_of_nonneg (by omega : 0 ≤ norm d), Int.toNat_of_nonneg hk_nn, hk.symm]
        omega⟩
      exact Nat.dvd_trans hrr hnd_q2
    have hr_eq1 : r = q1 := by
      rcases hq1.2 r (nat_prime_dvd_pow hr γ1 hr_q1γ) with h1 | heq
      · have := hr.1; omega
      · exact heq
    have hr_eq2 : r = q2 := by
      rcases hq2.2 r (nat_prime_dvd_pow hr γ2 hr_q2γ) with h1 | heq
      · have := hr.1; omega
      · exact heq
    exact hq12 (hr_eq1.symm.trans hr_eq2)
  -- Now inspect any primitive representation `c0² + d0² = c = q1^γ1 * q2^γ2`!
  intro c0 d0 _hd0_1 hd0_lt hcop_cd hcd_sq hrad_sub
  let z : GInt := ⟨(c0 : Int), (d0 : Int)⟩
  have hnorm_z : norm z = (((q1 ^ γ1) * (q2 ^ γ2) : Nat) : Int) := by
    have hcast := congrArg (fun x : Nat => (x : Int)) (hcd_sq.trans hc_def)
    dsimp [z, norm]
    simpa using hcast
  have hdvd_zz1 : ((ofInt (q1 : Int)) ^ γ1) ∣₉ (z * conj z) := by
    refine ⟨(ofInt (q2 : Int)) ^ γ2, ?_⟩
    rw [mul_conj, hnorm_z, ← ofInt_pow, ← ofInt_pow, ← ofInt_mul,
        ← nat_cast_pow q1 γ1, ← nat_cast_pow q2 γ2]
    simp
  have hdvd_zz2 : ((ofInt (q2 : Int)) ^ γ2) ∣₉ (z * conj z) := by
    refine ⟨(ofInt (q1 : Int)) ^ γ1, ?_⟩
    rw [mul_conj, hnorm_z, ← ofInt_pow, ← ofInt_pow, ← ofInt_mul,
        ← nat_cast_pow q1 γ1, ← nat_cast_pow q2 γ2]
    simp
    rw [Int.mul_comm]
  have hcop_z : Nat.Coprime z.re.natAbs z.im.natAbs := hcop_cd
  have hch1 := gaussian_split_factor_choice hq1 hπ1_p hcπ1_p hnπ1 hπ1_c hcop_π1 hγ1 hcop_z hdvd_zz1
  have hch2 := gaussian_split_factor_choice hq2 hπ2_p hcπ2_p hnπ2 hπ2_c hcop_π2 hγ2 hcop_z hdvd_zz2
  -- Note `π_j^γ_j = ε_j⁻¹ * w_j` (`w_j = ⟨u_j, v_j⟩`), so `π_j^γ_j` is unit-associate to `w_j`
  -- and `(conj π_j)^γ_j` is unit-associate to `conj w_j`!
  let w1 : GInt := ⟨(u1 : Int), (v1 : Int)⟩
  let w2 : GInt := ⟨(u2 : Int), (v2 : Int)⟩
  obtain ⟨ε1_inv, hε1_inv⟩ := hε1_u
  obtain ⟨ε2_inv, hε2_inv⟩ := hε2_u
  have hε1_inv_u : IsUnitG ε1_inv := ⟨ε1, by rw [mul_comm, hε1_inv]⟩
  have hε2_inv_u : IsUnitG ε2_inv := ⟨ε2, by rw [mul_comm, hε2_inv]⟩
  have hπ1_w1 : π1 ^ γ1 = ε1_inv * w1 := by
    change w1 = ε1 * (π1 ^ γ1) at hw1_eq
    rw [hw1_eq, ← mul_assoc, mul_comm ε1_inv ε1, hε1_inv, one_mul]
  have hπ2_w2 : π2 ^ γ2 = ε2_inv * w2 := by
    change w2 = ε2 * (π2 ^ γ2) at hw2_eq
    rw [hw2_eq, ← mul_assoc, mul_comm ε2_inv ε2, hε2_inv, one_mul]
  have hcπ1_cw1 : (conj π1) ^ γ1 = conj ε1_inv * conj w1 := by
    rw [← conj_pow, hπ1_w1, conj_mul]
  have hcπ2_cw2 : (conj π2) ^ γ2 = conj ε2_inv * conj w2 := by
    rw [← conj_pow, hπ2_w2, conj_mul]
  have hconj_unit : ∀ u : GInt, IsUnitG u → IsUnitG (conj u) := by
    intro u hu; rw [isUnitG_iff_norm_eq_one] at hu ⊢; rwa [norm_conj]
  -- Helper: if `f1 ∣₉ z` and `f2 ∣₉ z` with `norm f1 = q1^γ1`, `norm f2 = q2^γ2`,
  -- then `z = u * (f1 * f2)` for some unit `u`!
  have hcombine : ∀ f1 f2 : GInt,
      norm f1 = ((q1 ^ γ1 : Nat) : Int) → norm f2 = ((q2 ^ γ2 : Nat) : Int) →
      (f1 ∣₉ z) → (f2 ∣₉ z) → ∃ u : GInt, IsUnitG u ∧ z = u * (f1 * f2) := by
    intro f1 f2 hnf1 hnf2 ⟨g1, hg1⟩ hf2_z
    have hcop_12 := hcop_q1_q2_gint f1 f2 hnf1 hnf2
    obtain ⟨u, hu_eq⟩ : f2 ∣₉ g1 := euclid_dvdG (isCoprimeG_symm hcop_12) (hg1 ▸ hf2_z)
    have hz_eq : z = u * (f1 * f2) := by
      rw [hg1, hu_eq]; apply GInt.ext <;> simp <;> grind
    have hu_unit : IsUnitG u := by
      rw [isUnitG_iff_norm_eq_one]
      have hn := congrArg GInt.norm hz_eq
      rw [hnorm_z, norm_mul, norm_mul, hnf1, hnf2] at hn
      have hcast_prod : (((q1 ^ γ1) * (q2 ^ γ2) : Nat) : Int) =
          ((q1 ^ γ1 : Nat) : Int) * ((q2 ^ γ2 : Nat) : Int) := by simp
      rw [hcast_prod] at hn
      have hpos1 : 0 < ((q1 ^ γ1 : Nat) : Int) := by
        rw [nat_cast_pow]; exact int_pow_pos (by have := hq1.1; omega) γ1
      have hpos2 : 0 < ((q2 ^ γ2 : Nat) : Int) := by
        rw [nat_cast_pow]; exact int_pow_pos (by have := hq2.1; omega) γ2
      have hpos : 0 < ((q1 ^ γ1 : Nat) : Int) * ((q2 ^ γ2 : Nat) : Int) := Int.mul_pos hpos1 hpos2
      have : (((q1 ^ γ1 : Nat) : Int) * ((q2 ^ γ2 : Nat) : Int)) * 1 =
          (((q1 ^ γ1 : Nat) : Int) * ((q2 ^ γ2 : Nat) : Int)) * norm u := by grind
      exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
    exact ⟨u, hu_unit, hz_eq⟩
  have hnf1_pos : norm (π1 ^ γ1) = ((q1 ^ γ1 : Nat) : Int) := by
    rw [norm_pow, hnπ1, nat_cast_pow]
  have hnf1_neg : norm ((conj π1) ^ γ1) = ((q1 ^ γ1 : Nat) : Int) := by
    rw [norm_pow, norm_conj, hnπ1, nat_cast_pow]
  have hnf2_pos : norm (π2 ^ γ2) = ((q2 ^ γ2 : Nat) : Int) := by
    rw [norm_pow, hnπ2, nat_cast_pow]
  have hnf2_neg : norm ((conj π2) ^ γ2) = ((q2 ^ γ2 : Nat) : Int) := by
    rw [norm_pow, norm_conj, hnπ2, nat_cast_pow]
  -- Compute `((w1 * w2)^2).re.natAbs = b` and `((w1 * conj w2)^2).re.natAbs = bp`!
  have hv1_le_u1 : v1 * v1 ≤ u1 * u1 := Nat.mul_le_mul (by omega) (by omega)
  have hv2_le_u2 : v2 * v2 ≤ u2 * u2 := Nat.mul_le_mul (by omega) (by omega)
  have hA1_int : (A1 : Int) = (u1 : Int) * (u1 : Int) - (v1 : Int) * (v1 : Int) := by
    dsimp [A1]
    have hsub : u1 * u1 = (u1 * u1 - v1 * v1) + v1 * v1 := by omega
    have hcast := congrArg (fun x : Nat => (x : Int)) hsub
    simp at hcast
    omega
  have hA2_int : (A2 : Int) = (u2 : Int) * (u2 : Int) - (v2 : Int) * (v2 : Int) := by
    dsimp [A2]
    have hsub : u2 * u2 = (u2 * u2 - v2 * v2) + v2 * v2 := by omega
    have hcast := congrArg (fun x : Nat => (x : Int)) hsub
    simp at hcast
    omega
  have hB1_int : (B1 : Int) = 2 * (u1 : Int) * (v1 : Int) := by simp [B1]
  have hB2_int : (B2 : Int) = 2 * (u2 : Int) * (v2 : Int) := by simp [B2]
  have hw12_abs : (((w1 * w2) ^ (2 : Nat)).re).natAbs = b := by
    rw [mul_pow, pow_two, pow_two]
    have hre : ((w1 * w1) * (w2 * w2)).re = (A1 : Int) * (A2 : Int) - (B1 : Int) * (B2 : Int) := by
      dsimp [w1, w2]; simp [hA1_int, hA2_int, hB1_int, hB2_int]; grind
    rw [hre]; dsimp [A1, B1, A2, B2]; exact hb_def.symm
  have hw1c2_abs : (((w1 * conj w2) ^ (2 : Nat)).re).natAbs = bp := by
    rw [mul_pow, pow_two, pow_two]
    have hre : ((w1 * w1) * (conj w2 * conj w2)).re = ((bp : Nat) : Int) := by
      dsimp [w1, w2, bp]; simp [hA1_int, hA2_int, hB1_int, hB2_int]; grind
    rw [hre]; rfl
  have hz_re_abs : ((z ^ (2 : Nat)).re).natAbs = c0 * c0 - d0 * d0 := by
    have hd_le_c : d0 * d0 ≤ c0 * c0 := Nat.mul_le_mul (by omega) (by omega)
    have hdiff : (c0 : Int) * (c0 : Int) - (d0 : Int) * (d0 : Int) =
        ((c0 * c0 - d0 * d0 : Nat) : Int) := by
      have hsub : c0 * c0 = (c0 * c0 - d0 * d0) + d0 * d0 := by omega
      have hcast := congrArg (fun x : Nat => (x : Int)) hsub
      simp at hcast
      omega
    have hre : (z ^ (2 : Nat)).re = ((c0 * c0 - d0 * d0 : Nat) : Int) := by
      simp [z]; grind
    rw [hre]; rfl
  -- Deduce `c0² - d0² = b` or `c0² - d0² = bp` across the 4 factor choices!
  have hD_b_or_bp : c0 * c0 - d0 * d0 = b ∨ c0 * c0 - d0 * d0 = bp := by
    rcases hch1 with hf1 | hf1 <;> rcases hch2 with hf2 | hf2
    · obtain ⟨u, hu, hz_u⟩ := hcombine _ _ hnf1_pos hnf2_pos hf1 hf2
      rw [hπ1_w1, hπ2_w2] at hz_u
      have hz_w : z = (u * (ε1_inv * ε2_inv)) * (w1 * w2) := by
        rw [hz_u]; apply GInt.ext <;> simp <;> grind
      have hu_all : IsUnitG (u * (ε1_inv * ε2_inv)) :=
        isUnitG_mul hu (isUnitG_mul hε1_inv_u hε2_inv_u)
      have habs := unit_mul_sq_re_natAbs hu_all hz_w
      rw [hz_re_abs, hw12_abs] at habs
      exact .inl habs
    · obtain ⟨u, hu, hz_u⟩ := hcombine _ _ hnf1_pos hnf2_neg hf1 hf2
      rw [hπ1_w1, hcπ2_cw2] at hz_u
      have hz_w : z = (u * (ε1_inv * conj ε2_inv)) * (w1 * conj w2) := by
        rw [hz_u]; apply GInt.ext <;> simp <;> grind
      have hu_all : IsUnitG (u * (ε1_inv * conj ε2_inv)) :=
        isUnitG_mul hu (isUnitG_mul hε1_inv_u (hconj_unit ε2_inv hε2_inv_u))
      have habs := unit_mul_sq_re_natAbs hu_all hz_w
      rw [hz_re_abs, hw1c2_abs] at habs
      exact .inr habs
    · obtain ⟨u, hu, hz_u⟩ := hcombine _ _ hnf1_neg hnf2_pos hf1 hf2
      rw [hcπ1_cw1, hπ2_w2] at hz_u
      have hz_w : z = (u * (conj ε1_inv * ε2_inv)) * conj (w1 * conj w2) := by
        rw [hz_u, conj_mul, conj_conj]; apply GInt.ext <;> simp <;> grind
      have hu_all : IsUnitG (u * (conj ε1_inv * ε2_inv)) :=
        isUnitG_mul hu (isUnitG_mul (hconj_unit ε1_inv hε1_inv_u) hε2_inv_u)
      have habs := unit_mul_sq_re_natAbs hu_all hz_w
      have hconj_re : (((conj (w1 * conj w2)) ^ (2 : Nat)).re).natAbs =
          (((w1 * conj w2) ^ (2 : Nat)).re).natAbs := by rw [← conj_pow]; rfl
      rw [hz_re_abs, hconj_re, hw1c2_abs] at habs
      exact .inr habs
    · obtain ⟨u, hu, hz_u⟩ := hcombine _ _ hnf1_neg hnf2_neg hf1 hf2
      rw [hcπ1_cw1, hcπ2_cw2] at hz_u
      have hz_w : z = (u * (conj ε1_inv * conj ε2_inv)) * conj (w1 * w2) := by
        rw [hz_u, conj_mul]; apply GInt.ext <;> simp <;> grind
      have hu_all : IsUnitG (u * (conj ε1_inv * conj ε2_inv)) :=
        isUnitG_mul hu (isUnitG_mul (hconj_unit ε1_inv hε1_inv_u) (hconj_unit ε2_inv hε2_inv_u))
      have habs := unit_mul_sq_re_natAbs hu_all hz_w
      have hconj_re : (((conj (w1 * w2)) ^ (2 : Nat)).re).natAbs =
          (((w1 * w2) ^ (2 : Nat)).re).natAbs := by rw [← conj_pow]; rfl
      rw [hz_re_abs, hconj_re, hw12_abs] at habs
      exact .inl habs
  rcases hD_b_or_bp with hDb | hDbp
  · rw [hDb]; intro p _ hpb; exact hpb
  · exfalso
    -- `bp ≥ 3` has a prime divisor `r ∣ bp`, and `hrad_sub` gives `r ∣ b`, contradicting `gcd(b, bp) = 1`!
    obtain ⟨r, hr, hr_bp⟩ := exists_nat_prime_dvd (by omega : 2 ≤ bp)
    have hr_b : r ∣ b := hrad_sub r hr (hDbp ▸ hr_bp)
    have hrg : r ∣ Nat.gcd b bp := Nat.dvd_gcd hr_b hr_bp
    rw [hcop_b_bp] at hrg
    have := Nat.le_of_dvd (by decide) hrg; have := hr.1; omega

end TeraiConjecture
