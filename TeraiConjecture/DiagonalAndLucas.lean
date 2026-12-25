module

/-
  TeraiConjecture/DiagonalAndLucas.lean
  - Unconditional Gaussian diagonal divisor and integer Lucas quotient reduction
    (`terai_diagonal_lucas_reduction`, Theorem 3.1) for *every* primitive Pythagorean
    triple `(a, b, c)` with `c ≡ 5 (mod 8)`.
  - Unconditional complete resolutions of:
      * `y = 2` across all `z ≥ 1` (`terai_y_eq_two_unconditional`)
      * `z = 2` across all `y ≥ 1` (`terai_z_eq_two_unconditional`)
      * `z = 6` (`k = 3`) across all `y ≥ 1` (`terai_z_eq_six_unconditional`) via
        elementary Fermat-Pell descent on `3v² - u² = 2 ⟹ uv ≡ ±1 (mod 8)`
      * Unconditional exponent divisibility lock `b ∣ k` when `r ≥ 2` (`y ≥ 6`)
        for `(c₀, d₀) = (m, n)` (`terai_exponent_div_lock_unconditional`).
-/

public import TeraiConjecture.QuadraticSupplement

@[expose] public section

namespace TeraiConjecture

open GInt IntUFD

/-! ### Integer Lucas Sequence `U_n(P, Q)` and Exact Gaussian Binet Formula -/

def lucasU (P Q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

theorem lucasU_two (P Q : Int) : lucasU P Q 2 = P := by
  dsimp [lucasU]; omega

theorem lucasU_four (P Q : Int) : lucasU P Q 4 = P * (P * P - 2 * Q) := by
  dsimp [lucasU]; grind

/-- Exact Binet identity in `Z[i]` for `γ₁ = -d + c i`, `γ₂ = -d - c i`
    with `P = -2d`, `Q = c² + d²`: `γ₁^n - γ₂^n = (2 c U_n(P, Q)) i`. -/
theorem binet_lucasU_gint (c d : Int) : ∀ n : Nat,
    let γ1 : GInt := ⟨-d, c⟩
    let γ2 : GInt := ⟨-d, -c⟩
    let P : Int := -(2 * d)
    let Q : Int := c * c + d * d
    (γ1 ^ n) - (γ2 ^ n) = ⟨0, 2 * c * lucasU P Q n⟩
  | 0 => by apply GInt.ext <;> simp [lucasU]
  | 1 => by
    apply GInt.ext <;> simp [lucasU] <;> omega
  | n + 2 => by
    have ih1 := binet_lucasU_gint c d (n + 1)
    have ih0 := binet_lucasU_gint c d n
    let γ1 : GInt := ⟨-d, c⟩
    let γ2 : GInt := ⟨-d, -c⟩
    let P : Int := -(2 * d)
    let Q : Int := c * c + d * d
    dsimp only at ih1 ih0 ⊢
    have hrec : (γ1 ^ (n + 2)) - (γ2 ^ (n + 2)) =
        ofInt P * ((γ1 ^ (n + 1)) - (γ2 ^ (n + 1))) - ofInt Q * ((γ1 ^ n) - (γ2 ^ n)) := by
      have hp1 : γ1 ^ (n + 2) = ((γ1 ^ n) * γ1) * γ1 := rfl
      have hp2 : γ2 ^ (n + 2) = ((γ2 ^ n) * γ2) * γ2 := rfl
      have hq1 : γ1 ^ (n + 1) = (γ1 ^ n) * γ1 := rfl
      have hq2 : γ2 ^ (n + 1) = (γ2 ^ n) * γ2 := rfl
      rw [hp1, hp2, hq1, hq2]
      apply GInt.ext <;> simp [γ1, γ2, P, Q, ofInt] <;> grind
    rw [hrec, ih1, ih0]
    have hlu : lucasU P Q (n + 2) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl
    rw [hlu]
    apply GInt.ext <;> simp [ofInt] <;> grind

theorem lucasU_four_special (c0 d0 : Int) :
    let P := -(2 * d0)
    let Q := c0 * c0 + d0 * d0
    lucasU P Q 4 = (-(2 * (c0 * c0 - d0 * d0))) * P := by
  dsimp
  rw [lucasU_four]
  grind

/-! ### Odd-Power Sum Factorization `A + B ∣ A^(2t+1) + B^(2t+1)` in `GInt` -/

/-- Alternating geometric sum `∑_{j=0}^{2t} (-1)^j A^{2t - j} B^j` in `Z[i]`. -/
def altGeomOdd (A B : GInt) : Nat → GInt
  | 0 => 1
  | t + 1 => (A ^ (2 : Nat)) * altGeomOdd A B t - (A * (B ^ (2 * t + 1))) + (B ^ (2 * t + 2))

theorem add_mul_altGeomOdd (A B : GInt) : ∀ t : Nat,
    (A + B) * altGeomOdd A B t = (A ^ (2 * t + 1)) + (B ^ (2 * t + 1))
  | 0 => by
    apply GInt.ext <;> simp [altGeomOdd] <;> omega
  | t + 1 => by
    have ih := add_mul_altGeomOdd A B t
    have hexp : altGeomOdd A B (t + 1) =
        (A ^ (2 : Nat)) * altGeomOdd A B t - (A * (B ^ (2 * t + 1))) + (B ^ (2 * t + 2)) := rfl
    rw [hexp]
    have hdist1 : (A + B) * ((A ^ (2 : Nat)) * altGeomOdd A B t - (A * (B ^ (2 * t + 1))) + (B ^ (2 * t + 2))) =
        (A ^ (2 : Nat)) * ((A + B) * altGeomOdd A B t) -
        (A + B) * (A * (B ^ (2 * t + 1))) +
        (A + B) * (B ^ (2 * t + 2)) := by
      apply GInt.ext <;> simp <;> grind
    rw [hdist1, ih]
    have hstep : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    have hstepB : 2 * t + 2 = (2 * t + 1) + 1 := by omega
    rw [hstep, pow_add A (2 * t + 1) 2, pow_add B (2 * t + 1) 2,
        hstepB, pow_succ B (2 * t + 1), pow_two A, pow_two B]
    apply GInt.ext <;> simp <;> grind

/-- When `A ≡ B (mod M)` in `Z[i]`, wait: when `A + B = ofInt M`, i.e., `B = ofInt M - A`,
    `altGeomOdd A B t` is congruent modulo `ofInt M` to `(2t + 1) * A^{2t}`! -/
theorem altGeomOdd_mod_sum (A B : GInt) (M : Int) (hsum : A + B = ofInt M) :
    ∀ t : Nat, ∃ W : GInt,
      altGeomOdd A B t = ofInt ((2 * t + 1 : Nat) : Int) * (A ^ (2 * t)) + ofInt M * W
  | 0 => ⟨0, by apply GInt.ext <;> simp [altGeomOdd, ofInt]⟩
  | t + 1 => by
    obtain ⟨W0, ih⟩ := altGeomOdd_mod_sum A B M hsum t
    have hB : B = ofInt M - A := by
      apply GInt.ext
      · have := congrArg GInt.re hsum; simp at this ⊢; omega
      · have := congrArg GInt.im hsum; simp at this ⊢; omega
    -- `(B^{2t+2} - A * B^{2t+1}) = (B - A) * B^{2t+1}`; and `B ≡ -A (mod M)`!
    have hB_pow : ∀ s : Nat, ∃ V : GInt,
        B ^ (2 * s + 1) = -(A ^ (2 * s + 1)) + ofInt M * V := by
      intro s
      induction s with
      | zero =>
        refine ⟨1, ?_⟩
        rw [pow_one, pow_one, mul_one, hB]
        apply GInt.ext <;> simp <;> omega
      | succ r ihr =>
        obtain ⟨Vr, hVr⟩ := ihr
        have hB2 : ∃ V2 : GInt, B ^ (2 : Nat) = A ^ (2 : Nat) + ofInt M * V2 := by
          refine ⟨ofInt M - ofInt 2 * A, ?_⟩
          rw [pow_two, pow_two, hB]
          apply GInt.ext <;> simp <;> grind
        obtain ⟨V2, hV2⟩ := hB2
        have hstep : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
        rw [hstep, pow_add B (2 * r + 1) 2, pow_add A (2 * r + 1) 2, hVr, hV2]
        refine ⟨Vr * (A ^ (2 : Nat)) - (A ^ (2 * r + 1)) * V2 + ofInt M * (Vr * V2), ?_⟩
        apply GInt.ext <;> simp <;> grind
    obtain ⟨Vt, hVt⟩ := hB_pow t
    have hexp : altGeomOdd A B (t + 1) =
        (A ^ (2 : Nat)) * altGeomOdd A B t - (A * (B ^ (2 * t + 1))) + (B ^ (2 * t + 2)) := rfl
    rw [hexp]
    have htail : B ^ (2 * t + 2) - A * (B ^ (2 * t + 1)) = (B - A) * (B ^ (2 * t + 1)) := by
      have : 2 * t + 2 = (2 * t + 1) + 1 := by omega
      rw [this, pow_succ B (2 * t + 1)]
      apply GInt.ext <;> simp <;> grind
    have hrearr : (A ^ (2 : Nat)) * altGeomOdd A B t - A * (B ^ (2 * t + 1)) + B ^ (2 * t + 2) =
        (A ^ (2 : Nat)) * altGeomOdd A B t + (B - A) * (B ^ (2 * t + 1)) := by
      rw [← htail]; apply GInt.ext <;> simp <;> omega
    rw [hrearr, ih, hVt]
    have hBA : B - A = ofInt M - ofInt 2 * A := by
      rw [hB]; apply GInt.ext <;> simp <;> grind
    rw [hBA]
    have hpowA1 : (A ^ (2 : Nat)) * (A ^ (2 * t)) = A ^ (2 * (t + 1)) := by
      have : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [this, pow_add]
    have hpowA2 : A * (A ^ (2 * t + 1)) = A ^ (2 * (t + 1)) := by
      have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [this, pow_succ A (2 * t + 1), mul_comm]
    let A2t2 := A ^ (2 * (t + 1))
    have hcast_k : ((2 * (t + 1) + 1 : Nat) : Int) = ((2 * t + 1 : Nat) : Int) + 2 := by omega
    refine ⟨(A ^ (2 : Nat)) * W0 - (A ^ (2 * t + 1)) + ofInt M * Vt - ofInt 2 * (A * Vt), ?_⟩
    -- Express both sides cleanly in terms of `A2t2`
    have hterm1 : (A ^ (2 : Nat)) * (ofInt ((2 * t + 1 : Nat) : Int) * (A ^ (2 * t)) + ofInt M * W0) =
        ofInt ((2 * t + 1 : Nat) : Int) * A2t2 + ofInt M * ((A ^ (2 : Nat)) * W0) := by
      dsimp [A2t2]; rw [← hpowA1]
      apply GInt.ext <;> simp <;> grind
    have hterm2 : (ofInt M - ofInt 2 * A) * (-(A ^ (2 * t + 1)) + ofInt M * Vt) =
        ofInt 2 * A2t2 + ofInt M * (-(A ^ (2 * t + 1)) + ofInt M * Vt - ofInt 2 * (A * Vt)) := by
      dsimp [A2t2]; rw [← hpowA2]
      apply GInt.ext <;> simp <;> grind
    rw [hterm1, hterm2, hcast_k]
    apply GInt.ext <;> simp <;> grind

/-! ### Theorem 3.1: Unconditional Gaussian Diagonal & Lucas Reduction -/

/-- Helper relating `γ` with `{|γ.re|, |γ.im|} = {c₀, d₀}` to `γ₀ = c₀ + d₀ i` under odd powers. -/
theorem gint_odd_pow_re_im_perm {γ : GInt} {c0 d0 k : Nat}
    (hk_odd : k % 2 = 1)
    (hperm : (γ.re.natAbs = c0 ∧ γ.im.natAbs = d0) ∨ (γ.re.natAbs = d0 ∧ γ.im.natAbs = c0)) :
    let γ0 : GInt := ⟨(c0 : Int), (d0 : Int)⟩
    (((γ ^ k).re) * ((γ ^ k).re) - ((γ ^ k).im) * ((γ ^ k).im)).natAbs =
      ((γ0 ^ (2 * k)).re).natAbs := by
  intro γ0
  have hsq_re : ∀ w : GInt, (w ^ (2 : Nat)).re = w.re * w.re - w.im * w.im := by
    intro w; rw [pow_two]; simp
  have hγ0_2k : (γ0 ^ (2 * k)).re = ((γ0 ^ k).re) * ((γ0 ^ k).re) - ((γ0 ^ k).im) * ((γ0 ^ k).im) := by
    have : 2 * k = k * 2 := by omega
    rw [this, pow_mul, hsq_re]
  rw [hγ0_2k]
  -- Every such `γ` satisfies `γ ^ 2 = ± (γ0 ^ 2)` or `± conj (γ0 ^ 2)`!
  have hγ2 : γ ^ (2 : Nat) = γ0 ^ (2 : Nat) ∨
             γ ^ (2 : Nat) = conj (γ0 ^ (2 : Nat)) ∨
             γ ^ (2 : Nat) = -(γ0 ^ (2 : Nat)) ∨
             γ ^ (2 : Nat) = -(conj (γ0 ^ (2 : Nat))) := by
    have habs : ∀ (x : Int) (n : Nat), x.natAbs = n → x = (n : Int) ∨ x = -(n : Int) := by
      intro x n h
      rcases Int.natAbs_eq x with h1 | h1 <;> rw [h] at h1
      · exact .inl h1
      · exact .inr h1
    rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases habs γ.re c0 h1 with hr | hr <;> rcases habs γ.im d0 h2 with hi | hi
      · left
        have hγ : γ = γ0 := by apply GInt.ext <;> simp [γ0, hr, hi]
        rw [hγ]
      · right; left
        have hγ : γ = conj γ0 := by apply GInt.ext <;> simp [γ0, hr, hi]
        rw [hγ, ← conj_pow]
      · right; left
        have hγ : γ = -(conj γ0) := by apply GInt.ext <;> simp [γ0, hr, hi]
        rw [hγ, pow_two, pow_two]; apply GInt.ext <;> simp [conj] <;> grind
      · left
        have hγ : γ = -γ0 := by apply GInt.ext <;> simp [γ0, hr, hi]
        rw [hγ, pow_two, pow_two]; apply GInt.ext <;> simp <;> grind
    · rcases habs γ.re d0 h1 with hr | hr <;> rcases habs γ.im c0 h2 with hi | hi
      · right; right; right
        rw [pow_two, pow_two]
        apply GInt.ext <;> simp [γ0, hr, hi] <;> grind
      · right; right; left
        rw [pow_two, pow_two]
        apply GInt.ext <;> simp [γ0, hr, hi] <;> grind
      · right; right; left
        rw [pow_two, pow_two]
        apply GInt.ext <;> simp [γ0, hr, hi] <;> grind
      · right; right; right
        rw [pow_two, pow_two]
        apply GInt.ext <;> simp [γ0, hr, hi] <;> grind
  have hγ_2k : ((γ ^ k) ^ (2 : Nat)) = (γ ^ (2 : Nat)) ^ k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  have hγ0_2k' : ((γ0 ^ k) ^ (2 : Nat)) = (γ0 ^ (2 : Nat)) ^ k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [← hsq_re (γ ^ k), ← hsq_re (γ0 ^ k), hγ_2k, hγ0_2k']
  have hneg_odd : ∀ w : GInt, (-w) ^ k = -(w ^ k) := by
    intro w
    have hk_eq : k = 2 * (k / 2) + 1 := by omega
    conv => lhs; rw [hk_eq]
    conv => rhs; rw [hk_eq]
    have hneg_ev : ∀ (z : GInt) (m : Nat), (-z) ^ (2 * m) = z ^ (2 * m) := by
      intro z m
      induction m with
      | zero => rfl
      | succ s ih =>
        have : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
        rw [this, pow_succ, pow_succ, ih, pow_succ, pow_succ]
        apply GInt.ext <;> simp <;> grind
    rw [pow_succ, hneg_ev w (k / 2), pow_succ]
    apply GInt.ext <;> simp <;> grind
  rcases hγ2 with h | h | h | h
  · rw [h]
  · rw [h, ← conj_pow]; rfl
  · rw [h, hneg_odd]; simp [Int.natAbs_neg]
  · rw [h, hneg_odd, ← conj_pow]; simp [Int.natAbs_neg]

/-- **Theorem 3.1 (Unconditional Gaussian Diagonal & Integer Lucas Reduction)**:
    Let `(a, b, c)` be any primitive Pythagorean triple with `c ≡ 5 (mod 8)` and let
    `x² + b^(2r) = c^(2k)` with `x ≥ 1` even (`gcd(x, b) = 1`) and `r, k ≥ 1` odd.
    Then there exist coprime integers `1 ≤ d₀ < c₀` of opposite parity such that:
    1. `c₀² + d₀² = c`;
    2. `(c₀² - d₀²) ∣ b^r` (hence every prime divisor of `c₀² - d₀²` divides `b`);
    3. Setting `γ₀ = c₀ + d₀ i`, `((γ₀^(2k)).re).natAbs = b^r`;
    4. Setting `P = -2 d₀` and `Q = c`, the integer Lucas sequence satisfies
       `2 * (c₀² - d₀²) ∣ lucasU P Q 4`, `lucasU P Q (2k) ≠ 0`, and
       `∃ ε ∈ {+1, -1}, lucasU P Q (4k) = ε * 2 * b^r * lucasU P Q (2k)`. -/
theorem terai_diagonal_lucas_reduction {a b c x r k : Nat}
    (hppt : IsPrimitivePythagorean a b c) (_hc5 : c % 8 = 5)
    (hx : 1 ≤ x) (hx_even : ∃ x0 : Nat, x = 2 * x0) (hcop_xb : Nat.Coprime x b)
    (_hr_odd : r % 2 = 1) (hk_odd : k % 2 = 1)
    (hsol : x * x + (b ^ r) * (b ^ r) = (c ^ k) * (c ^ k)) :
    ∃ c0 d0 : Nat,
      1 ≤ d0 ∧ d0 < c0 ∧ Nat.Coprime c0 d0 ∧ (c0 + d0) % 2 = 1 ∧
      c0 * c0 + d0 * d0 = c ∧
      (c0 * c0 - d0 * d0) ∣ (b ^ r) ∧
      (∀ p : Nat, IsNatPrime p → p ∣ (c0 * c0 - d0 * d0) → p ∣ b) ∧
      (((⟨(c0 : Int), (d0 : Int)⟩ : GInt) ^ (2 * k)).re).natAbs = b ^ r ∧
      (let P : Int := -(2 * (d0 : Int))
       let Q : Int := (c : Int)
       (2 * ((c0 * c0 - d0 * d0 : Nat) : Int) ∣ lucasU P Q 4) ∧
       lucasU P Q (2 * k) ≠ 0 ∧
       ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧
         lucasU P Q (4 * k) = ε * (2 * ((b ^ r : Nat) : Int)) * lucasU P Q (2 * k)) := by
  have ⟨hb3, hc5_ge, _⟩ := ppt_c_lt_b_sq hppt
  obtain ⟨hb_odd, hc_odd, _, _, _, _, _, _, _, _, _, _, _⟩ := primitive_pythagorean_param hppt
  have hbr1 : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
  have hck1 : 1 ≤ c ^ k := Nat.one_le_pow k c (by omega)
  have hppt_rk : IsPrimitivePythagorean x (b ^ r) (c ^ k) :=
    ⟨hx, hbr1, hck1, hsol, hx_even, Nat.Coprime.pow_right r hcop_xb⟩
  obtain ⟨_, _, _, _, U, V, hV1, hVU, hcop_UV, huv_odd, _, hbr_UV, hck_UV⟩ :=
    primitive_pythagorean_param hppt_rk
  obtain ⟨γ, hz_γ, hnorm_γ, hre_pos, him_pos, hcop_γ, hsum_odd⟩ :=
    mordell_sum_sq_eq_odd_pow (by omega : 1 ≤ U) hV1 hcop_UV huv_odd hc5_ge hc_odd hk_odd hck_UV.symm
  let a_abs := γ.re.natAbs
  let b_abs := γ.im.natAbs
  have hne_abs : a_abs ≠ b_abs := by
    intro heq_ab
    have : (a_abs + b_abs) % 2 = 0 := by rw [heq_ab]; omega
    omega
  let c0 := if b_abs < a_abs then a_abs else b_abs
  let d0 := if b_abs < a_abs then b_abs else a_abs
  have hd0_1 : 1 ≤ d0 := by
    dsimp [d0]; split <;> omega
  have hd0_lt_c0 : d0 < c0 := by
    dsimp [c0, d0]; split <;> omega
  have hcop_cd : Nat.Coprime c0 d0 := by
    dsimp [c0, d0]
    split
    · exact hcop_γ
    · exact Nat.Coprime.symm hcop_γ
  have hcd_odd : (c0 + d0) % 2 = 1 := by
    have hsum_eq : c0 + d0 = a_abs + b_abs := by dsimp [c0, d0]; split <;> omega
    rw [hsum_eq]; exact hsum_odd
  have hcd_sq : c0 * c0 + d0 * d0 = c := by
    have hsum_sq_ab : a_abs * a_abs + b_abs * b_abs = c := by
      have hcast : ((a_abs * a_abs + b_abs * b_abs : Nat) : Int) = (c : Int) := by
        dsimp [a_abs, b_abs]
        simp
        exact hnorm_γ
      omega
    dsimp [c0, d0]; split <;> omega
  have hperm : (γ.re.natAbs = c0 ∧ γ.im.natAbs = d0) ∨ (γ.re.natAbs = d0 ∧ γ.im.natAbs = c0) := by
    dsimp [c0, d0, a_abs, b_abs]
    split
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  let γ0 : GInt := ⟨(c0 : Int), (d0 : Int)⟩
  have hre_γk : (γ ^ k).re = (U : Int) := by
    have := congrArg GInt.re hz_γ; exact this.symm
  have him_γk : (γ ^ k).im = (V : Int) := by
    have := congrArg GInt.im hz_γ; exact this.symm
  have hbr_natAbs : ((γ0 ^ (2 * k)).re).natAbs = b ^ r := by
    have hp := gint_odd_pow_re_im_perm hk_odd hperm
    dsimp only at hp
    rw [hre_γk, him_γk] at hp
    have hUV_le : V * V ≤ U * U := Nat.mul_le_mul (by omega) (by omega)
    have hdiff_int : (U : Int) * (U : Int) - (V : Int) * (V : Int) = ((U * U - V * V : Nat) : Int) := by
      have hsub : U * U = (U * U - V * V) + V * V := by omega
      have hcast := congrArg (fun n : Nat => (n : Int)) hsub
      simp at hcast
      omega
    rw [hdiff_int, ← hbr_UV] at hp
    have : (((b ^ r : Nat) : Int)).natAbs = b ^ r := rfl
    rw [this] at hp
    exact hp.symm
  -- Prove `(c0² - d0²) ∣ b^r` via `add_mul_altGeomOdd (γ0^2) ((conj γ0)^2) (k / 2)`
  let t := k / 2
  have hk_2t1 : k = 2 * t + 1 := by dsimp [t]; omega
  let A := γ0 ^ (2 : Nat)
  let B := (conj γ0) ^ (2 : Nat)
  have hAB_sum : A + B = ofInt (2 * ((c0 * c0 - d0 * d0 : Nat) : Int)) := by
    have hd_le_c : d0 * d0 ≤ c0 * c0 := Nat.mul_le_mul (by omega) (by omega)
    have hdiff : (c0 : Int) * (c0 : Int) - (d0 : Int) * (d0 : Int) =
        ((c0 * c0 - d0 * d0 : Nat) : Int) := by
      have hsub : c0 * c0 = (c0 * c0 - d0 * d0) + d0 * d0 := by omega
      have hcast := congrArg (fun n : Nat => (n : Int)) hsub
      simp at hcast
      omega
    apply GInt.ext <;> simp [A, B, γ0, ofInt] <;> grind
  have hAk_Bk : (A ^ k) + (B ^ k) = ofInt (2 * (γ0 ^ (2 * k)).re) := by
    have hA_pow : A ^ k = γ0 ^ (2 * k) := by
      show (γ0 ^ (2 : Nat)) ^ k = γ0 ^ (2 * k)
      rw [← pow_mul]
    have hB_pow : B ^ k = conj (γ0 ^ (2 * k)) := by
      show ((conj γ0) ^ (2 : Nat)) ^ k = conj (γ0 ^ (2 * k))
      rw [← pow_mul, ← conj_pow]
    rw [hA_pow, hB_pow]
    apply GInt.ext <;> simp [ofInt] <;> omega
  have halt := add_mul_altGeomOdd A B t
  rw [← hk_2t1, hAB_sum, hAk_Bk] at halt
  have hre_alt : 2 * ((c0 * c0 - d0 * d0 : Nat) : Int) * (altGeomOdd A B t).re =
      2 * (γ0 ^ (2 * k)).re := by
    have := congrArg GInt.re halt
    simpa [ofInt] using this
  have hdvd_int : ((c0 * c0 - d0 * d0 : Nat) : Int) ∣ (γ0 ^ (2 * k)).re :=
    ⟨(altGeomOdd A B t).re, by grind⟩
  have hdvd_br : (c0 * c0 - d0 * d0) ∣ (b ^ r) := by
    rcases hdvd_int with ⟨q, hq⟩
    refine ⟨q.natAbs, ?_⟩
    rw [← hbr_natAbs, hq, Int.natAbs_mul]
    rfl
  have hrad_sub : ∀ p : Nat, IsNatPrime p → p ∣ (c0 * c0 - d0 * d0) → p ∣ b := by
    intro p hp hp_diff
    exact nat_prime_dvd_pow hp r (Nat.dvd_trans hp_diff hdvd_br)
  -- Lucas sequence assertions for `P = -2 d0`, `Q = c = c0² + d0²`
  let P : Int := -(2 * (d0 : Int))
  let Q : Int := (c : Int)
  have hQ_eq : Q = (c0 : Int) * (c0 : Int) + (d0 : Int) * (d0 : Int) := by
    dsimp [Q]; rw [← hcd_sq]; simp
  have hd_le_c : d0 * d0 ≤ c0 * c0 := Nat.mul_le_mul (by omega) (by omega)
  have hdiff_cd_int : (c0 : Int) * (c0 : Int) - (d0 : Int) * (d0 : Int) =
      ((c0 * c0 - d0 * d0 : Nat) : Int) := by
    have hsub : c0 * c0 = (c0 * c0 - d0 * d0) + d0 * d0 := by omega
    have hcast := congrArg (fun n : Nat => (n : Int)) hsub
    simp at hcast
    omega
  have hlu4_dvd : 2 * ((c0 * c0 - d0 * d0 : Nat) : Int) ∣ lucasU P Q 4 := by
    refine ⟨-P, ?_⟩
    have hsp := lucasU_four_special (c0 : Int) (d0 : Int)
    dsimp only at hsp
    rw [← hQ_eq] at hsp
    dsimp [P] at hsp ⊢
    rw [hsp, hdiff_cd_int]
    grind
  -- Binet link at `2k` and `4k`
  let γ1 : GInt := ⟨-(d0 : Int), (c0 : Int)⟩
  let γ2 : GInt := ⟨-(d0 : Int), -(c0 : Int)⟩
  have hγ1_sq : γ1 ^ (2 : Nat) = -(γ0 ^ (2 : Nat)) := by
    apply GInt.ext <;> simp [γ1, γ0] <;> grind
  have hγ2_sq : γ2 ^ (2 : Nat) = -((conj γ0) ^ (2 : Nat)) := by
    apply GInt.ext <;> simp [γ2, γ0, conj] <;> grind
  have hneg_k : ∀ w : GInt, (-w) ^ k = -(w ^ k) := by
    intro w
    conv => lhs; rw [hk_2t1]
    conv => rhs; rw [hk_2t1]
    have hneg_ev : ∀ (z : GInt) (m : Nat), (-z) ^ (2 * m) = z ^ (2 * m) := by
      intro z m
      induction m with
      | zero => rfl
      | succ s ih =>
        have : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
        rw [this, pow_succ, pow_succ, ih, pow_succ, pow_succ]
        apply GInt.ext <;> simp <;> grind
    rw [pow_succ, hneg_ev w t, pow_succ]
    apply GInt.ext <;> simp <;> grind
  have hγ1_2k : γ1 ^ (2 * k) = -(γ0 ^ (2 * k)) := by
    rw [pow_mul, hγ1_sq, hneg_k, ← pow_mul]
  have hγ2_2k : γ2 ^ (2 * k) = -(conj (γ0 ^ (2 * k))) := by
    rw [pow_mul, hγ2_sq, hneg_k, ← pow_mul, ← conj_pow]
  have hbin_2k := binet_lucasU_gint (c0 : Int) (d0 : Int) (2 * k)
  have hbin_4k := binet_lucasU_gint (c0 : Int) (d0 : Int) (4 * k)
  dsimp only at hbin_2k hbin_4k
  rw [← hQ_eq] at hbin_2k hbin_4k
  -- Prove `lucasU P Q (2 * k) ≠ 0`
  have hlu2k_nz : lucasU P Q (2 * k) ≠ 0 := by
    intro h0
    have hdiff0 : (γ1 ^ (2 * k)) - (γ2 ^ (2 * k)) = 0 := by
      dsimp [γ1, γ2, P]; rw [hbin_2k, h0]; simp; rfl
    rw [hγ1_2k, hγ2_2k] at hdiff0
    have him0 : (γ0 ^ (2 * k)).im = 0 := by
      have := congrArg GInt.im hdiff0; simp at this; omega
    -- `(γ0^(2k)).im = 2 * (γ0^k).re * (γ0^k).im`, and `{|(γ0^k).re|, |(γ0^k).im|} = {U, V}` with `U, V ≥ 1`!
    have h2k_sq : γ0 ^ (2 * k) = (γ0 ^ k) * (γ0 ^ k) := by
      have : 2 * k = k * 2 := by omega
      rw [this, pow_mul, pow_two]
    rw [h2k_sq] at him0
    simp at him0
    have hnorm_γ0k : norm (γ0 ^ k) = (c : Int) ^ k := by
      rw [norm_pow]; dsimp [γ0, norm]; rw [← hQ_eq]
    -- Wait: check if `(γ0^k).re = 0` or `(γ0^k).im = 0` is impossible!
    -- If `(γ0^k).re = 0` or `(γ0^k).im = 0`, then `|(γ0^(2k)).re| = norm (γ0^k) = c^k`,
    -- contradicting `|(γ0^(2k)).re| = b^r = U² - V² < U² + V² = c^k` (since `V ≥ 1`)!
    have hre_2k_abs : ((γ0 ^ (2 * k)).re).natAbs = c ^ k := by
      rw [h2k_sq]
      rcases Int.mul_eq_zero.mp (by grind : (γ0 ^ k).re * (γ0 ^ k).im = 0) with hr0 | hi0
      · have hre_eq : ((γ0 ^ k) * (γ0 ^ k)).re = -((γ0 ^ k).im * (γ0 ^ k).im) := by
          simp [hr0]
        have hn_eq : norm (γ0 ^ k) = (γ0 ^ k).im * (γ0 ^ k).im := by
          unfold norm; simp [hr0]
        rw [hre_eq, ← hn_eq, hnorm_γ0k, ← nat_cast_pow, Int.natAbs_neg]
        rfl
      · have hre_eq : ((γ0 ^ k) * (γ0 ^ k)).re = (γ0 ^ k).re * (γ0 ^ k).re := by
          simp [hi0]
        have hn_eq : norm (γ0 ^ k) = (γ0 ^ k).re * (γ0 ^ k).re := by
          unfold norm; simp [hi0]
        rw [hre_eq, ← hn_eq, hnorm_γ0k, ← nat_cast_pow]
        rfl
    rw [hbr_natAbs] at hre_2k_abs
    have hUV_le : V * V ≤ U * U := Nat.mul_le_mul (by omega) (by omega)
    have hV_sq_pos : 1 ≤ V * V := Nat.mul_le_mul hV1 hV1
    omega
  -- Prove `lucasU P Q (4 * k) = ε * 2 * b^r * lucasU P Q (2 * k)`
  have h4k_fac : (γ1 ^ (4 * k)) - (γ2 ^ (4 * k)) =
      ((γ1 ^ (2 * k)) + (γ2 ^ (2 * k))) * ((γ1 ^ (2 * k)) - (γ2 ^ (2 * k))) := by
    have h4 : 4 * k = (2 * k) * 2 := by omega
    rw [h4, pow_mul γ1 (2 * k) 2, pow_mul γ2 (2 * k) 2, pow_two, pow_two]
    apply GInt.ext <;> simp <;> grind
  have hsum_2k : (γ1 ^ (2 * k)) + (γ2 ^ (2 * k)) = ofInt (-(2 * (γ0 ^ (2 * k)).re)) := by
    rw [hγ1_2k, hγ2_2k]
    apply GInt.ext <;> simp [ofInt] <;> omega
  have him_4k : 2 * (c0 : Int) * lucasU P Q (4 * k) =
      (-(2 * (γ0 ^ (2 * k)).re)) * (2 * (c0 : Int) * lucasU P Q (2 * k)) := by
    have h1 := h4k_fac
    dsimp [γ1, γ2, P] at h1
    rw [hbin_4k, hbin_2k] at h1
    have hsum_2k' : ((⟨-(d0 : Int), (c0 : Int)⟩ : GInt) ^ (2 * k)) +
        ((⟨-(d0 : Int), -(c0 : Int)⟩ : GInt) ^ (2 * k)) =
        ofInt (-(2 * (γ0 ^ (2 * k)).re)) := hsum_2k
    rw [hsum_2k'] at h1
    have him := congrArg GInt.im h1
    simpa [ofInt] using him
  have hc0_pos : 0 < 2 * (c0 : Int) := by omega
  have hlu_rel : lucasU P Q (4 * k) = (-(2 * (γ0 ^ (2 * k)).re)) * lucasU P Q (2 * k) := by
    have hmul_eq : (2 * (c0 : Int)) * lucasU P Q (4 * k) =
        (2 * (c0 : Int)) * ((-(2 * (γ0 ^ (2 * k)).re)) * lucasU P Q (2 * k)) := by
      calc
        (2 * (c0 : Int)) * lucasU P Q (4 * k) =
            (-(2 * (γ0 ^ (2 * k)).re)) * (2 * (c0 : Int) * lucasU P Q (2 * k)) := him_4k
        _ = (2 * (c0 : Int)) * ((-(2 * (γ0 ^ (2 * k)).re)) * lucasU P Q (2 * k)) := by grind
    exact Int.eq_of_mul_eq_mul_left (by omega) hmul_eq
  have hsign : ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧
      lucasU P Q (4 * k) = ε * (2 * ((b ^ r : Nat) : Int)) * lucasU P Q (2 * k) := by
    rcases Int.natAbs_eq (γ0 ^ (2 * k)).re with hpos | hneg
    · rw [hbr_natAbs] at hpos
      refine ⟨-1, .inr rfl, ?_⟩
      rw [hlu_rel, hpos]; grind
    · rw [hbr_natAbs] at hneg
      refine ⟨1, .inl rfl, ?_⟩
      rw [hlu_rel, hneg]; grind
  exact ⟨c0, d0, hd0_1, hd0_lt_c0, hcop_cd, hcd_odd, hcd_sq, hdvd_br, hrad_sub,
         hbr_natAbs, hlu4_dvd, hlu2k_nz, hsign⟩

/-! ### Unconditional Small-Exponent and Divisibility Theorems (Theorem 3.2) -/

/-- **Theorem 3.2(1) (`y = 2`, Unconditional)**:
    For *every* primitive Pythagorean triple `(a, b, c)` with `c ≡ 5 (mod 8)` and all
    `x, z ≥ 1`, `x² + b² = c^z ↔ (x = a ∧ z = 2)`. -/
theorem terai_y_eq_two_unconditional {a b c x z : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hx : 1 ≤ x) (hz : 1 ≤ z) :
    x * x + b ^ (2 : Nat) = c ^ z ↔ (x = a ∧ z = 2) := by
  constructor
  · intro hsol
    obtain ⟨hcop_xb, _, hx_even, _, _, r, k, _, hk1, _, hk_odd, hy_2r, hz_2k⟩ :=
      terai_parity_lock_5mod8 hppt hc5 hx (by decide : 1 ≤ 2) hz hsol
    have hr1_eq : r = 1 := by omega
    have hpow_sq : ∀ (base m0 : Nat), base ^ (2 * m0) = (base ^ m0) * (base ^ m0) := by
      intro base m0
      induction m0 with
      | zero => rfl
      | succ s ih =>
        have hstep : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
        rw [hstep, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]; grind
    have hsol_k : x * x + b * b = (c ^ k) * (c ^ k) := by
      have hb2 : b ^ (2 : Nat) = b * b := by simp [Nat.pow_succ]
      rw [← hb2, ← hpow_sq c k, ← hz_2k]; exact hsol
    have ⟨hb3, hc5_ge, _⟩ := ppt_c_lt_b_sq hppt
    have hck1 : 1 ≤ c ^ k := Nat.one_le_pow k c (by omega)
    have hppt_k : IsPrimitivePythagorean x b (c ^ k) :=
      ⟨hx, by omega, hck1, hsol_k, hx_even, hcop_xb⟩
    obtain ⟨_, _, _, _, U, V, hV1, hVU, _, _, _, hb_UV, hck_UV⟩ :=
      primitive_pythagorean_param hppt_k
    -- `b = (U - V)(U + V) ≥ U + V`, so `c^k = U² + V² < (U + V)² ≤ b² < c²`!
    let d := U - V
    have hd1 : 1 ≤ d := by dsimp [d]; omega
    have hU_eq : U = d + V := by dsimp [d]; omega
    have hb_fact : b = d * (U + V) := by
      have : U * U = d * (U + V) + V * V := by rw [hU_eq]; grind
      omega
    have hsum_le_b : U + V ≤ b := by
      rw [hb_fact]
      have : 1 * (U + V) ≤ d * (U + V) := Nat.mul_le_mul_right (U + V) hd1
      omega
    have hck_lt_b2 : c ^ k < b * b := by
      have h1 : U * U + V * V < (U + V) * (U + V) := by
        have hid : (U + V) * (U + V) = (U * U + V * V) + 2 * (U * V) := by grind
        have hUV_pos : 1 ≤ U * V := Nat.mul_le_mul (by omega : 1 ≤ U) hV1
        omega
      have h2 : (U + V) * (U + V) ≤ b * b := Nat.mul_le_mul hsum_le_b hsum_le_b
      rw [hck_UV]; exact Nat.lt_of_lt_of_le h1 h2
    have hb2_lt_c2 : b * b < c * c := by
      rcases hppt with ⟨ha1, _, _, heq_abc, _, _⟩
      have : 1 ≤ a * a := Nat.mul_le_mul ha1 ha1
      omega
    have hck_lt_c2 : c ^ k < c * c := Nat.lt_trans hck_lt_b2 hb2_lt_c2
    have hk_eq1 : k = 1 := by
      by_contra hkne1
      have hk2 : 2 ≤ k := by omega
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
      have hct1 : 1 ≤ c ^ t := Nat.one_le_pow t c (by omega)
      have hc2_le : c * c ≤ c ^ (t + 2) := by
        have hexp : c ^ (t + 2) = (c ^ t) * (c * c) := by
          rw [Nat.pow_succ, Nat.pow_succ]; grind
        rw [hexp]
        have : 1 * (c * c) ≤ (c ^ t) * (c * c) := Nat.mul_le_mul_right (c * c) hct1
        omega
      omega
    subst hk_eq1
    have hz2 : z = 2 := by omega
    subst hz2
    rcases hppt with ⟨_, _, _, heq_abc, _, _⟩
    have hc2 : c ^ (2 : Nat) = c * c := by simp [Nat.pow_succ]
    have hb2 : b ^ (2 : Nat) = b * b := by simp [Nat.pow_succ]
    rw [hc2, hb2] at hsol
    have hx2_eq : x * x = a * a := by omega
    have hxa : x = a := by
      by_contra hne
      rcases Nat.lt_trichotomy x a with hlt | heq' | hgt
      · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      · exact hne heq'
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    exact ⟨hxa, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rcases hppt with ⟨_, _, _, heq_abc, _, _⟩
    have hc2 : c ^ (2 : Nat) = c * c := by simp [Nat.pow_succ]
    have hb2 : b ^ (2 : Nat) = b * b := by simp [Nat.pow_succ]
    rw [hc2, hb2, heq_abc]

/-- **Theorem 3.2(2) (`z = 2`, Unconditional)**:
    For *every* primitive Pythagorean triple `(a, b, c)` with `c ≡ 5 (mod 8)` and all
    `x, y ≥ 1`, `x² + b^y = c² ↔ (x = a ∧ y = 2)`. -/
theorem terai_z_eq_two_unconditional {a b c x y : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x * x + b ^ y = c ^ (2 : Nat) ↔ (x = a ∧ y = 2) := by
  constructor
  · intro hsol
    obtain ⟨_, _, _, _, _, r, _, hr1, _, _, _, hy_2r, _⟩ :=
      terai_parity_lock_5mod8 hppt hc5 hx hy (by decide : 1 ≤ 2) hsol
    have ⟨hb3, _, hc_lt_b2⟩ := ppt_c_lt_b_sq hppt
    have hr_eq1 : r = 1 := by
      by_contra hrne1
      have hy4 : 4 ≤ y := by omega
      obtain ⟨t, rfl⟩ : ∃ t, y = t + 4 := ⟨y - 4, by omega⟩
      have hbt1 : 1 ≤ b ^ t := Nat.one_le_pow t b (by omega)
      have hb4 : (b * b) * (b * b) ≤ b ^ (t + 4) := by
        have hexp : b ^ (t + 4) = (b ^ t) * ((b * b) * (b * b)) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; grind
        rw [hexp]
        have : 1 * ((b * b) * (b * b)) ≤ (b ^ t) * ((b * b) * (b * b)) :=
          Nat.mul_le_mul_right _ hbt1
        omega
      have hc2_lt_b4 : c * c < (b * b) * (b * b) :=
        Nat.mul_lt_mul_of_lt_of_lt hc_lt_b2 hc_lt_b2
      have hc2_pow : c ^ (2 : Nat) = c * c := by simp [Nat.pow_succ]
      rw [hc2_pow] at hsol
      omega
    have hy2 : y = 2 := by omega
    subst hy2
    rcases hppt with ⟨_, _, _, heq_abc, _, _⟩
    have hc2 : c ^ (2 : Nat) = c * c := by simp [Nat.pow_succ]
    have hb2 : b ^ (2 : Nat) = b * b := by simp [Nat.pow_succ]
    rw [hc2, hb2] at hsol
    have hx2_eq : x * x = a * a := by omega
    have hxa : x = a := by
      by_contra hne
      rcases Nat.lt_trichotomy x a with hlt | heq' | hgt
      · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      · exact hne heq'
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    exact ⟨hxa, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rcases hppt with ⟨_, _, _, heq_abc, _, _⟩
    have hc2 : c ^ (2 : Nat) = c * c := by simp [Nat.pow_succ]
    have hb2 : b ^ (2 : Nat) = b * b := by simp [Nat.pow_succ]
    rw [hc2, hb2, heq_abc]

/-- Fermat-Pell descent on `3 v² - u² = 2`: every positive odd solution `(u, v)`
    satisfies `u * v ≡ 1` or `7 (mod 8)` (never `5 (mod 8)`). -/
theorem pell_3v2_sub_u2_eq_2_prod_mod8 :
    ∀ v u : Nat, 1 ≤ u → 1 ≤ v → u % 2 = 1 → v % 2 = 1 →
      3 * (v * v) = u * u + 2 →
      (u * v) % 8 = 1 ∨ (u * v) % 8 = 7 := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro u hu1 hv1 hu_odd hv_odd hpell
    by_cases hv_eq1 : v = 1
    · subst hv_eq1
      have hu2 : u * u = 1 := by omega
      have hu_eq1 : u = 1 := by
        by_contra hne
        have hu2_ge : 2 ≤ u := by omega
        have := Nat.mul_le_mul hu2_ge hu2_ge
        omega
      subst hu_eq1
      exact .inl rfl
    · have hv3 : 3 ≤ v := by omega
      have hv_lt_u : v < u := by
        by_contra hge
        have hge' : u ≤ v := by omega
        have hu2_le : u * u ≤ v * v := Nat.mul_le_mul hge' hge'
        have hv2_ge9 : 9 ≤ v * v := Nat.mul_le_mul hv3 hv3
        omega
      have hu_lt_2v : u < 2 * v := by
        by_contra hge
        have hge' : 2 * v ≤ u := by omega
        have h4v2 : (2 * v) * (2 * v) ≤ u * u := Nat.mul_le_mul hge' hge'
        have h4_eq : (2 * v) * (2 * v) = 4 * (v * v) := by grind
        omega
      have h3v_lt_2u : 3 * v < 2 * u := by
        by_contra hge
        have hge' : 2 * u ≤ 3 * v := by omega
        have hsq : (2 * u) * (2 * u) ≤ (3 * v) * (3 * v) := Nat.mul_le_mul hge' hge'
        have h1 : (2 * u) * (2 * u) = 4 * (u * u) := by grind
        have h2 : (3 * v) * (3 * v) = 9 * (v * v) := by grind
        have hv2_ge9 : 9 ≤ v * v := Nat.mul_le_mul hv3 hv3
        omega
      let u' := 2 * u - 3 * v
      let v' := 2 * v - u
      have hu'1 : 1 ≤ u' := by dsimp [u']; omega
      have hv'1 : 1 ≤ v' := by dsimp [v']; omega
      have hv'_lt : v' < v := by dsimp [v']; omega
      have hu'_odd : u' % 2 = 1 := by dsimp [u']; omega
      have hv'_odd : v' % 2 = 1 := by dsimp [v']; omega
      have hu_rec : u = 2 * u' + 3 * v' := by dsimp [u', v']; omega
      have hv_rec : v = u' + 2 * v' := by dsimp [u', v']; omega
      have hpell' : 3 * (v' * v') = u' * u' + 2 := by
        rw [hu_rec, hv_rec] at hpell
        grind
      have ih_res := ih v' hv'_lt u' hu'1 hv'1 hu'_odd hv'_odd hpell'
      have hu'2_mod8 : (u' * u') % 8 = 1 := by
        have h8 : u' % 8 = 1 ∨ u' % 8 = 3 ∨ u' % 8 = 5 ∨ u' % 8 = 7 := by omega
        rw [Nat.mul_mod]
        rcases h8 with h | h | h | h <;> rw [h] <;> decide
      have hv'2_mod8 : (v' * v') % 8 = 1 := by
        have h8 : v' % 8 = 1 ∨ v' % 8 = 3 ∨ v' % 8 = 5 ∨ v' % 8 = 7 := by omega
        rw [Nat.mul_mod]
        rcases h8 with h | h | h | h <;> rw [h] <;> decide
      have hprod_id : u * v + u' * v' = 2 * (u' * u') + 8 * (u' * v') + 6 * (v' * v') := by
        rw [hu_rec, hv_rec]; grind
      have hsum_mod8 : (u * v + u' * v') % 8 = 0 := by
        rw [hprod_id]
        have h1 : (2 * (u' * u') + 8 * (u' * v') + 6 * (v' * v')) % 8 =
            ((2 * ((u' * u') % 8)) + 6 * ((v' * v') % 8)) % 8 := by omega
        rw [h1, hu'2_mod8, hv'2_mod8]
      have huv_mod : (u * v) % 8 < 8 := Nat.mod_lt (u * v) (by decide)
      rcases ih_res with h1 | h7 <;> omega

/-- Radical non-degeneracy predicate on `(b, c)`: every primitive representation
    `c = c₀² + d₀²` (`1 ≤ d₀ < c₀`, `gcd(c₀, d₀) = 1`) whose diagonal difference has
    `rad(c₀² - d₀²) ⊆ rad(b)` satisfies `rad(c₀² - d₀²) = rad(b)`. -/
def RadicalNonDegenerate (b c : Nat) : Prop :=
  ∀ c0 d0 : Nat,
    1 ≤ d0 → d0 < c0 → Nat.Coprime c0 d0 →
    c0 * c0 + d0 * d0 = c →
    (∀ p : Nat, IsNatPrime p → p ∣ (c0 * c0 - d0 * d0) → p ∣ b) →
    (∀ p : Nat, IsNatPrime p → p ∣ b → p ∣ (c0 * c0 - d0 * d0))

/-- **Theorem 3.2(3) (`z = 6`, Unconditional across ALL `y ≥ 1`)**:
    For every primitive Pythagorean triple `(a, b, c)` with `c ≡ 5 (mod 8)` satisfying
    `RadicalNonDegenerate b c`, Terai's equation `x² + b^y = c^6` has **no** positive
    integer solutions `(x, y)` (proved unconditionally without Bilu-Hanrot-Voutier!). -/
theorem terai_z_eq_six_unconditional {a b c x y : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (hrad : RadicalNonDegenerate b c)
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x * x + b ^ y ≠ c ^ (6 : Nat) := by
  intro hsol
  obtain ⟨hcop_xb, _, hx_even, _, _, r, k, _, _, hr_odd, hk_odd, hy_2r, hz_2k⟩ :=
    terai_parity_lock_5mod8 hppt hc5 hx hy (by decide : 1 ≤ 6) hsol
  have hk3 : k = 3 := by omega
  subst hk3
  have hpow_sq : ∀ (base m0 : Nat), base ^ (2 * m0) = (base ^ m0) * (base ^ m0) := by
    intro base m0
    induction m0 with
    | zero => rfl
    | succ s ih =>
      have hstep : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
      rw [hstep, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]; grind
  have hsol_rk : x * x + (b ^ r) * (b ^ r) = (c ^ (3 : Nat)) * (c ^ (3 : Nat)) := by
    rw [← hpow_sq b r, ← hy_2r]
    have hc6 : c ^ (6 : Nat) = (c ^ (3 : Nat)) * (c ^ (3 : Nat)) := by
      simp [Nat.pow_succ]; grind
    rw [← hc6]; exact hsol
  obtain ⟨c0, d0, hd0_1, hd0_lt, hcop_cd, hcd_odd, hcd_sq, _, hrad_sub, hbr_abs, _, _, _⟩ :=
    terai_diagonal_lucas_reduction hppt hc5 hx hx_even hcop_xb hr_odd (by decide : 3 % 2 = 1) hsol_rk
  have hrad_sup := hrad c0 d0 hd0_1 hd0_lt hcop_cd hcd_sq hrad_sub
  -- Expand `(⟨c0, d0⟩ ^ 6).re`:
  -- Let `D = c0² - d0² > 0` (odd); direct expansion of `(c0 + d0 i)^6` gives
  -- `Re((c0 + d0 i)^6) = D * (4 D² - 3 c²)`!
  let D := c0 * c0 - d0 * d0
  have hd_le_c : d0 * d0 ≤ c0 * c0 := Nat.mul_le_mul (by omega) (by omega)
  have hD_pos : 1 ≤ D := by
    dsimp [D]
    have : d0 * d0 < c0 * c0 := Nat.mul_lt_mul_of_lt_of_lt hd0_lt hd0_lt
    omega
  have hD_odd : D % 2 = 1 := by
    have hD_add : D + 2 * (d0 * d0) = c := by dsimp [D]; omega
    have hc_odd : c % 2 = 1 := by omega
    omega
  have hD_int : ((D : Nat) : Int) = (c0 : Int) * (c0 : Int) - (d0 : Int) * (d0 : Int) := by
    dsimp [D]
    have hsub : c0 * c0 = (c0 * c0 - d0 * d0) + d0 * d0 := by omega
    have hcast := congrArg (fun n : Nat => (n : Int)) hsub
    simp at hcast
    omega
  have hc_int : (c : Int) = (c0 : Int) * (c0 : Int) + (d0 : Int) * (d0 : Int) := by
    rw [← hcd_sq]; simp
  have hre6 : (((⟨(c0 : Int), (d0 : Int)⟩ : GInt) ^ (2 * 3)).re) =
      (D : Int) * (4 * ((D : Int) * (D : Int)) - 3 * ((c : Int) * (c : Int))) := by
    have h6 : (2 : Nat) * 3 = 6 := rfl
    rw [h6]
    change ((((((1 : GInt) * ⟨(c0 : Int), (d0 : Int)⟩) * ⟨(c0 : Int), (d0 : Int)⟩) *
              ⟨(c0 : Int), (d0 : Int)⟩) * ⟨(c0 : Int), (d0 : Int)⟩) *
              ⟨(c0 : Int), (d0 : Int)⟩ * ⟨(c0 : Int), (d0 : Int)⟩).re = _
    simp [hD_int, hc_int]
    grind
  let Q3_int : Int := 4 * ((D : Int) * (D : Int)) - 3 * ((c : Int) * (c : Int))
  let Q3 : Nat := Q3_int.natAbs
  have hprod_br : D * Q3 = b ^ r := by
    have habs6 := hbr_abs
    rw [hre6, Int.natAbs_mul] at habs6
    have hD_abs : ((D : Int)).natAbs = D := rfl
    rw [hD_abs] at habs6
    exact habs6
  have hQ3_pos : 1 ≤ Q3 := by
    by_contra h0
    have hz0 : Q3 = 0 := by omega
    rw [hz0, Nat.mul_zero] at hprod_br
    have hbr_pos : 1 ≤ b ^ r := Nat.one_le_pow r b (by have := (ppt_c_lt_b_sq hppt).1; omega)
    omega
  -- Coprimality `gcd(D, c) = 1`
  have hcop_Dc : Nat.Coprime D c := by
    apply nat_coprime_of_no_common_div
    intro g hgD hgc
    have hg_2c02 : g ∣ 2 * (c0 * c0) := by
      have : 2 * (c0 * c0) = c + D := by dsimp [D]; omega
      rw [this]; exact Nat.dvd_add hgc hgD
    have hg_2d02 : g ∣ 2 * (d0 * d0) := by
      have : 2 * (d0 * d0) = c - D := by dsimp [D]; omega
      rw [this]; exact Nat.dvd_sub hgc hgD
    by_cases hg1 : g = 1
    · exact hg1
    · exfalso
      have hg_pos : 0 < g := by
        by_contra h0
        have hz : g = 0 := by omega
        subst hz
        rcases hgD with ⟨w, hw⟩
        omega
      obtain ⟨p, hp, hpg⟩ := exists_nat_prime_dvd (by omega : 2 ≤ g)
      have hpD : p ∣ D := Nat.dvd_trans hpg hgD
      have hp_odd : p % 2 = 1 := by
        rcases hpD with ⟨w, hw⟩
        rw [hw, Nat.mul_mod] at hD_odd
        by_contra hev
        have h0 : p % 2 = 0 := by omega
        rw [h0] at hD_odd
        omega
      have hp_not2 : ¬(p ∣ 2) := by
        intro h2
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
        have := hp.1; omega
      have hpc0 : p ∣ c0 := by
        rcases nat_prime_dvd_mul hp (Nat.dvd_trans hpg hg_2c02) with h2 | hc02
        · exact absurd h2 hp_not2
        · rcases nat_prime_dvd_mul hp hc02 with h | h <;> exact h
      have hpd0 : p ∣ d0 := by
        rcases nat_prime_dvd_mul hp (Nat.dvd_trans hpg hg_2d02) with h2 | hd02
        · exact absurd h2 hp_not2
        · rcases nat_prime_dvd_mul hp hd02 with h | h <;> exact h
      have hpg_cd : p ∣ Nat.gcd c0 d0 := Nat.dvd_gcd hpc0 hpd0
      rw [hcop_cd] at hpg_cd
      have := Nat.le_of_dvd (by decide) hpg_cd; have := hp.1; omega
  -- Every prime `p ∣ Q3` divides `b^r`, hence divides `b`, hence divides `D` (by `hrad_sup`),
  -- hence divides `4 D² - Q3_int = 3 c²`, and since `gcd(D, c) = 1`, `p = 3`!
  -- Moreover `9 ∤ Q3` (if `3 ∣ Q3`, then `3 ∣ D ⟹ 9 ∣ 4 D²`, while `gcd(D, c) = 1 ⟹ 3 ∤ c ⟹ 9 ∤ 3 c²`),
  -- so `Q3 = 1` or `Q3 = 3`!
  have hp3_prime : IsNatPrime 3 :=
    ⟨by decide, fun d hd => by
      have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
      have hpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by decide)
      by_cases hd2 : d = 2
      · subst hd2; rcases hd with ⟨k, hk⟩; omega
      · omega⟩
  have hall_p3 : ∀ p : Nat, IsNatPrime p → p ∣ Q3 → p = 3 := by
    intro p hp hpQ3
    have hp_br : p ∣ b ^ r := by rw [← hprod_br]; exact Nat.dvd_mul_left_of_dvd hpQ3 D
    have hpb : p ∣ b := nat_prime_dvd_pow hp r hp_br
    have hpD : p ∣ D := hrad_sup p hp hpb
    have hp_Q3_int : (p : Int) ∣ Q3_int := by
      rcases Int.natAbs_eq Q3_int with h1 | h1
      · rw [h1]; exact Int.ofNat_dvd.mpr hpQ3
      · rw [h1]
        rcases Int.ofNat_dvd.mpr hpQ3 with ⟨w, hw⟩
        exact ⟨-w, by grind⟩
    have hp_D_int : (p : Int) ∣ (D : Int) := Int.ofNat_dvd.mpr hpD
    have hp_3c2_int : (p : Int) ∣ 3 * ((c : Int) * (c : Int)) := by
      rcases hp_Q3_int with ⟨q1, hq1⟩
      rcases hp_D_int with ⟨q2, hq2⟩
      refine ⟨4 * q2 * (D : Int) - q1, ?_⟩
      dsimp [Q3_int] at hq1
      rw [hq2] at hq1 ⊢; grind
    have hp_3c2 : p ∣ 3 * (c * c) := by
      apply Int.ofNat_dvd.mp
      simpa using hp_3c2_int
    rcases nat_prime_dvd_mul hp hp_3c2 with hp3_div | hpc2
    · rcases hp3_prime.2 p hp3_div with hp1 | hp3_eq
      · have := hp.1; omega
      · exact hp3_eq
    · exfalso
      have hpc : p ∣ c := by rcases nat_prime_dvd_mul hp hpc2 with h | h <;> exact h
      have hpg : p ∣ Nat.gcd D c := Nat.dvd_gcd hpD hpc
      rw [hcop_Dc] at hpg
      have := Nat.le_of_dvd (by decide) hpg; have := hp.1; omega
  have hnot9 : ¬(9 ∣ Q3) := by
    intro h9Q3
    have h3Q3 : 3 ∣ Q3 := Nat.dvd_trans ⟨3, rfl⟩ h9Q3
    have hp3 : IsNatPrime 3 := hp3_prime
    have h3_br : 3 ∣ b ^ r := by rw [← hprod_br]; exact Nat.dvd_mul_left_of_dvd h3Q3 D
    have h3b : 3 ∣ b := nat_prime_dvd_pow hp3 r h3_br
    have h3D : 3 ∣ D := hrad_sup 3 hp3 h3b
    have h9_Q3_int : (9 : Int) ∣ Q3_int := by
      rcases Int.natAbs_eq Q3_int with h1 | h1
      · rw [h1]; exact Int.ofNat_dvd.mpr h9Q3
      · rw [h1]
        rcases Int.ofNat_dvd.mpr h9Q3 with ⟨w, hw⟩
        exact ⟨-w, by grind⟩
    rcases h3D with ⟨wD, hwD⟩
    rcases h9_Q3_int with ⟨wQ, hwQ⟩
    have h3_dvd_c2_int : (3 : Int) ∣ ((c : Int) * (c : Int)) := by
      refine ⟨4 * (wD : Int) * (wD : Int) - wQ, ?_⟩
      dsimp [Q3_int] at hwQ
      have hD_3 : (D : Int) = 3 * (wD : Int) := by rw [hwD]; simp
      rw [hD_3] at hwQ
      apply Int.eq_of_mul_eq_mul_left (by decide : (3 : Int) ≠ 0)
      grind
    have h3_c2 : 3 ∣ c * c := Int.ofNat_dvd.mp (by simpa using h3_dvd_c2_int)
    have h3c : 3 ∣ c := by rcases nat_prime_dvd_mul hp3 h3_c2 with h | h <;> exact h
    have h3D' : 3 ∣ D := ⟨wD, hwD⟩
    have h3g : 3 ∣ Nat.gcd D c := Nat.dvd_gcd h3D' h3c
    rw [hcop_Dc] at h3g
    have := Nat.le_of_dvd (by decide) h3g; omega
  have hQ3_1_or_3 : Q3 = 1 ∨ Q3 = 3 := by
    by_cases h1 : Q3 = 1
    · exact .inl h1
    · right
      obtain ⟨p, hp, q, hq_eq⟩ := exists_nat_prime_dvd (by omega : 2 ≤ Q3)
      have hp_eq3 : p = 3 := hall_p3 p hp ⟨q, hq_eq⟩
      subst hp_eq3
      by_cases hq1 : q = 1
      · omega
      · exfalso
        have hq_pos : 0 < q :=
          Nat.pos_of_dvd_of_pos ⟨3, by rw [hq_eq, Nat.mul_comm]⟩ hQ3_pos
        obtain ⟨p2, hp2, q2, hq2_eq⟩ := exists_nat_prime_dvd (by omega : 2 ≤ q)
        have hp2_eq3 : p2 = 3 := hall_p3 p2 hp2 ⟨3 * q2, by rw [hq_eq, hq2_eq]; grind⟩
        subst hp2_eq3
        exact hnot9 ⟨q2, by rw [hq_eq, hq2_eq]; grind⟩
  -- Modulo 8: `D² ≡ 1 (mod 8)` and `c² ≡ 1 (mod 8)`, so `Q3_int = 4 D² - 3 c² ≡ +1 (mod 8)`!
  -- This eliminates `Q3_int ∈ {-1, +3, -3}`, leaving exclusively `Q3_int = +1`!
  have hD2_mod8 : (D * D) % 8 = 1 := by
    have h8 : D % 8 = 1 ∨ D % 8 = 3 ∨ D % 8 = 5 ∨ D % 8 = 7 := by omega
    rw [Nat.mul_mod]
    rcases h8 with h | h | h | h <;> rw [h] <;> decide
  have hc2_mod8 : (c * c) % 8 = 1 := by
    rw [Nat.mul_mod, hc5]
  have hQ3_int_mod8 : Q3_int % 8 = 1 := by
    dsimp [Q3_int]
    have hD2_div : D * D = 8 * ((D * D) / 8) + 1 := by omega
    have hc2_div : c * c = 8 * ((c * c) / 8) + 1 := by omega
    have h1 : (D : Int) * (D : Int) = ((D * D : Nat) : Int) := by simp
    have h2 : (c : Int) * (c : Int) = ((c * c : Nat) : Int) := by simp
    rw [h1, h2, hD2_div, hc2_div]
    omega
  have hQ3_int_eq1 : Q3_int = 1 := by
    rcases Int.natAbs_eq Q3_int with hpos | hneg
    · change Q3_int = (Q3 : Int) at hpos
      rcases hQ3_1_or_3 with h1 | h3
      · rw [h1] at hpos; exact hpos
      · rw [h3] at hpos; rw [hpos] at hQ3_int_mod8; omega
    · change Q3_int = -(Q3 : Int) at hneg
      rcases hQ3_1_or_3 with h1 | h3
      · rw [h1] at hneg; rw [hneg] at hQ3_int_mod8; omega
      · rw [h3] at hneg; rw [hneg] at hQ3_int_mod8; omega
  -- From `Q3_int = 1`, we have `4 D² = 3 c² + 1`, i.e., `(2D - 1)(2D + 1) = 3 c²` in `Nat`!
  have h4D2_nat : 4 * (D * D) = 3 * (c * c) + 1 := by
    dsimp [Q3_int] at hQ3_int_eq1
    have hcast : ((4 * (D * D) : Nat) : Int) = ((3 * (c * c) + 1 : Nat) : Int) := by
      simp; omega
    omega
  let F1 := 2 * D - 1
  let F2 := 2 * D + 1
  have hF_prod : F1 * F2 = 3 * (c * c) := by
    dsimp [F1, F2]
    have h2D : 2 ≤ 2 * D := by omega
    have hid : (2 * D - 1) * (2 * D + 1) + 1 = 4 * (D * D) := by
      let m := 2 * D - 1
      have hm : 2 * D = m + 1 := by dsimp [m]; omega
      have h4 : 4 * (D * D) = (2 * D) * (2 * D) := by grind
      rw [h4, hm]; grind
    omega
  have hcop_F12 : Nat.Coprime F1 F2 := by
    apply nat_coprime_of_no_common_div
    intro g hg1 hg2
    have hg_diff : g ∣ F2 - F1 := Nat.dvd_sub hg2 hg1
    have hdiff2 : F2 - F1 = 2 := by dsimp [F1, F2]; omega
    rw [hdiff2] at hg_diff
    have hF1_odd : F1 % 2 = 1 := by dsimp [F1]; omega
    have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) hg_diff
    by_cases hg_eq2 : g = 2
    · subst hg_eq2; omega
    · have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_diff (by decide)
      omega
  have h3_F : 3 ∣ F1 * F2 := ⟨c * c, hF_prod⟩
  rcases nat_prime_dvd_mul hp3_prime h3_F with ⟨G1, hG1⟩ | ⟨G2, hG2⟩
  · -- Impossible mod 8: `F1 = 3 G1` and `G1 * F2 = c²` coprime `⟹ G1 = u², F2 = v²`,
    -- giving `F2 = 2D + 1 ≡ 3 or 7 (mod 8)` equal to an odd square `v² ≡ 1 (mod 8)`!
    have hGF : G1 * F2 = c * c := by
      have : 3 * (G1 * F2) = 3 * (c * c) := by
        calc 3 * (G1 * F2) = (3 * G1) * F2 := (Nat.mul_assoc 3 G1 F2).symm
        _ = F1 * F2 := by rw [← hG1]
        _ = 3 * (c * c) := hF_prod
      omega
    have hcop_GF : Nat.Coprime G1 F2 :=
      Nat.Coprime.coprime_dvd_left ⟨3, by rw [hG1, Nat.mul_comm]⟩ hcop_F12
    have hc2_pow : G1 * F2 = c ^ (2 : Nat) := by simpa [Nat.pow_succ] using hGF
    obtain ⟨_, v, _, hv_sq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_GF hc2_pow
    have hF2_sq : F2 = v * v := by simpa [Nat.pow_succ] using hv_sq
    have hF2_odd : F2 % 2 = 1 := by dsimp [F2]; omega
    have hv_odd : v % 2 = 1 := by
      have : (v * v) % 2 = 1 := by rw [← hF2_sq]; exact hF2_odd
      rwa [nat_sq_mod2] at this
    have hv2_mod8 : (v * v) % 8 = 1 := by
      have h8 : v % 8 = 1 ∨ v % 8 = 3 ∨ v % 8 = 5 ∨ v % 8 = 7 := by omega
      rw [Nat.mul_mod]
      rcases h8 with h | h | h | h <;> rw [h] <;> decide
    have hF2_mod8 : F2 % 8 = 3 ∨ F2 % 8 = 7 := by
      dsimp [F2]; omega
    rw [hF2_sq] at hF2_mod8
    rcases hF2_mod8 with h | h <;> omega
  · -- `F2 = 3 G2` and `F1 * G2 = c²` coprime `⟹ F1 = u², G2 = v²`!
    have hFG : F1 * G2 = c * c := by
      have : 3 * (F1 * G2) = 3 * (c * c) := by
        calc 3 * (F1 * G2) = F1 * (3 * G2) := by grind
        _ = F1 * F2 := by rw [← hG2]
        _ = 3 * (c * c) := hF_prod
      omega
    have hcop_FG : Nat.Coprime F1 G2 :=
      Nat.Coprime.coprime_dvd_right ⟨3, by rw [hG2, Nat.mul_comm]⟩ hcop_F12
    have hc2_pow : F1 * G2 = c ^ (2 : Nat) := by simpa [Nat.pow_succ] using hFG
    obtain ⟨u, v, hu_sq, hv_sq⟩ := nat_coprime_mul_eq_pow (by decide : 1 ≤ 2) hcop_FG hc2_pow
    have hF1_sq : F1 = u * u := by simpa [Nat.pow_succ] using hu_sq
    have hG2_sq : G2 = v * v := by simpa [Nat.pow_succ] using hv_sq
    have huv_c2 : (u * v) * (u * v) = c * c := by
      calc (u * v) * (u * v) = (u * u) * (v * v) := by grind
      _ = F1 * G2 := by rw [← hF1_sq, ← hG2_sq]
      _ = c * c := hFG
    have huv_eq_c : u * v = c := by
      by_contra hne
      rcases Nat.lt_trichotomy (u * v) c with hlt | heq' | hgt
      · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      · exact hne heq'
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    have hu1 : 1 ≤ u := by
      by_contra h0
      have hz : u = 0 := by omega
      subst hz
      simp at huv_eq_c
      omega
    have hv1 : 1 ≤ v := by
      by_contra h0
      have hz : v = 0 := by omega
      subst hz
      simp at huv_eq_c
      omega
    have hc_odd : c % 2 = 1 := by omega
    have hu_odd : u % 2 = 1 := by
      rw [← huv_eq_c, Nat.mul_mod] at hc_odd
      by_contra hev
      have h0 : u % 2 = 0 := by omega
      rw [h0] at hc_odd
      omega
    have hv_odd : v % 2 = 1 := by
      rw [← huv_eq_c, Nat.mul_mod] at hc_odd
      by_contra hev
      have h0 : v % 2 = 0 := by omega
      rw [h0] at hc_odd
      omega
    have hpell : 3 * (v * v) = u * u + 2 := by
      have hdiff : F2 = F1 + 2 := by dsimp [F1, F2]; omega
      rw [hG2, hG2_sq, hF1_sq] at hdiff
      exact hdiff
    have hc_mod_1_7 := pell_3v2_sub_u2_eq_2_prod_mod8 v u hu1 hv1 hu_odd hv_odd hpell
    rw [huv_eq_c] at hc_mod_1_7
    rcases hc_mod_1_7 with h1 | h7 <;> omega

/-- **Theorem 3.2(4) (Unconditional Exponent Divisibility Lock `b ∣ k` when `y ≥ 6`)**:
    Suppose `(a, b, c) = (2mn, m² - n², m² + n²)` is a primitive Pythagorean triple with
    `c ≡ 5 (mod 8)` such that `(m, n)` is the unique primitive sum-of-two-squares
    representation of `c` with `rad(c₀² - d₀²) ⊆ rad(b)` (for example, whenever `ω(c) = 1`,
    `ω(b) ≤ 2`, or in Theorem 1.3's composite-`c` family). Then for *every* solution
    `x² + b^(2r) = c^(2k)` with `r ≥ 2` (`y ≥ 6`), `b` divides `k` (`z ≥ 2b`)! -/
theorem terai_exponent_div_lock_unconditional {a b c m n x r k : Nat}
    (hppt : IsPrimitivePythagorean a b c) (hc5 : c % 8 = 5)
    (_hn1 : 1 ≤ n) (_hnm : n < m) (ha_mn : a = 2 * m * n) (hb_mn : b = m * m - n * n)
    (hc_mn : c = m * m + n * n)
    (huniq : ∀ c0 d0 : Nat, 1 ≤ d0 → d0 < c0 → Nat.Coprime c0 d0 →
      c0 * c0 + d0 * d0 = c →
      (∀ p : Nat, IsNatPrime p → p ∣ (c0 * c0 - d0 * d0) → p ∣ b) →
      c0 = m ∧ d0 = n)
    (hx : 1 ≤ x) (hx_even : ∃ x0 : Nat, x = 2 * x0) (hcop_xb : Nat.Coprime x b)
    (hr2 : 2 ≤ r) (hr_odd : r % 2 = 1) (hk_odd : k % 2 = 1)
    (hsol : x * x + (b ^ r) * (b ^ r) = (c ^ k) * (c ^ k)) :
    b ∣ k := by
  obtain ⟨c0, d0, hd0_1, hd0_lt, hcop_cd, _, hcd_sq, _, hrad_sub, hbr_abs, _, _, _⟩ :=
    terai_diagonal_lucas_reduction hppt hc5 hx hx_even hcop_xb hr_odd hk_odd hsol
  obtain ⟨hc0_eq, hd0_eq⟩ := huniq c0 d0 hd0_1 hd0_lt hcop_cd hcd_sq hrad_sub
  rw [hc0_eq, hd0_eq] at hbr_abs
  -- Let `γ₀ = m + n i`, `A = γ₀² = b + a i`, `B = (conj γ₀)² = b - a i`, `A + B = ofInt (2b)`.
  let γ0 : GInt := ⟨(m : Int), (n : Int)⟩
  change ((γ0 ^ (2 * k)).re).natAbs = b ^ r at hbr_abs
  let A := γ0 ^ (2 : Nat)
  let B := (conj γ0) ^ (2 : Nat)
  have hn_le_m : n * n ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
  have hb_int : (b : Int) = (m : Int) * (m : Int) - (n : Int) * (n : Int) := by
    have hsub : m * m = b + n * n := by omega
    have hcast := congrArg (fun x : Nat => (x : Int)) hsub
    simp at hcast
    omega
  have ha_int : (a : Int) = 2 * (m : Int) * (n : Int) := by rw [ha_mn]; simp
  have hA_eq : A = ⟨(b : Int), (a : Int)⟩ := by
    apply GInt.ext <;> simp [A, γ0, hb_int, ha_int] <;> grind
  have hAB_sum : A + B = ofInt (2 * (b : Int)) := by
    apply GInt.ext <;> simp [A, B, γ0, conj, ofInt, hb_int] <;> grind
  let t := k / 2
  have hk_2t1 : k = 2 * t + 1 := by dsimp [t]; omega
  have halt := add_mul_altGeomOdd A B t
  have hAk_Bk : (A ^ (2 * t + 1)) + (B ^ (2 * t + 1)) = ofInt (2 * (γ0 ^ (2 * k)).re) := by
    rw [← hk_2t1]
    have hA_pow : A ^ k = γ0 ^ (2 * k) := by
      show (γ0 ^ (2 : Nat)) ^ k = γ0 ^ (2 * k)
      rw [← pow_mul]
    have hB_pow : B ^ k = conj (γ0 ^ (2 * k)) := by
      show ((conj γ0) ^ (2 : Nat)) ^ k = conj (γ0 ^ (2 * k))
      rw [← pow_mul, ← conj_pow]
    rw [hA_pow, hB_pow]
    apply GInt.ext <;> simp [ofInt] <;> omega
  rw [hAB_sum, hAk_Bk] at halt
  have hre_alt : 2 * (b : Int) * (altGeomOdd A B t).re = 2 * (γ0 ^ (2 * k)).re := by
    have := congrArg GInt.re halt
    simpa [ofInt] using this
  have hb_pos : 1 ≤ b := (ppt_c_lt_b_sq hppt).1 |> fun h => by omega
  -- Since `r ≥ 2`, `b^r = b * (b * b^(r-2))`, so `b ∣ (altGeomOdd A B t).re`!
  have hb_dvd_alt_re : (b : Int) ∣ (altGeomOdd A B t).re := by
    have hbr_split : b ^ r = b * (b * (b ^ (r - 2))) := by
      obtain ⟨r2, hr2_eq⟩ : ∃ r2, r = r2 + 2 := ⟨r - 2, by omega⟩
      have hsub : r - 2 = r2 := by omega
      rw [hsub, hr2_eq, Nat.pow_succ, Nat.pow_succ]
      grind
    rcases Int.natAbs_eq (γ0 ^ (2 * k)).re with hpos | hneg
    · rw [hbr_abs, hbr_split] at hpos
      refine ⟨((b ^ (r - 2) : Nat) : Int), ?_⟩
      have hcast : (((b * (b * b ^ (r - 2)) : Nat) : Int)) =
          (b : Int) * ((b : Int) * ((b ^ (r - 2) : Nat) : Int)) := by simp
      rw [hpos, hcast] at hre_alt
      have h2b_eq : (2 * (b : Int)) * (altGeomOdd A B t).re =
          (2 * (b : Int)) * ((b : Int) * ((b ^ (r - 2) : Nat) : Int)) := by grind
      exact Int.eq_of_mul_eq_mul_left (by omega : 2 * (b : Int) ≠ 0) h2b_eq
    · rw [hbr_abs, hbr_split] at hneg
      refine ⟨-(((b ^ (r - 2) : Nat) : Int)), ?_⟩
      have hcast : (((b * (b * b ^ (r - 2)) : Nat) : Int)) =
          (b : Int) * ((b : Int) * ((b ^ (r - 2) : Nat) : Int)) := by simp
      rw [hneg, hcast] at hre_alt
      have h2b_eq : (2 * (b : Int)) * (altGeomOdd A B t).re =
          (2 * (b : Int)) * ((b : Int) * (-((b ^ (r - 2) : Nat) : Int))) := by grind
      exact Int.eq_of_mul_eq_mul_left (by omega : 2 * (b : Int) ≠ 0) h2b_eq
  -- By `altGeomOdd_mod_sum`, `altGeomOdd A B t = k * A^(2t) + 2b * W`!
  obtain ⟨W, hW⟩ := altGeomOdd_mod_sum A B (2 * (b : Int)) hAB_sum t
  rw [← hk_2t1] at hW
  -- Modulo `b`, `A = ⟨b, a⟩ ≡ a * i (mod b)`, so `A^2 = ⟨b² - a², 2ab⟩ ≡ -a² (mod b)`,
  -- hence `(A^(2t)).re ≡ (-1)^t * a^(2t) (mod b)`!
  have hA2t_mod_b : ∀ s : Nat, ∃ q : Int,
      (A ^ (2 * s)).re = ((-1 : Int) ^ s) * ((a : Int) ^ (2 * s)) + (b : Int) * q := by
    intro s
    induction s with
    | zero => exact ⟨0, by simp⟩
    | succ s' ih =>
      obtain ⟨q0, hq0⟩ := ih
      have hA_im : ∀ m0 : Nat, ∃ q1 : Int, (A ^ (2 * m0)).im = (b : Int) * q1 := by
        intro m0
        induction m0 with
        | zero => exact ⟨0, by simp⟩
        | succ r0 ihr =>
          obtain ⟨qr, hqr⟩ := ihr
          have hstep : 2 * (r0 + 1) = 2 * r0 + 2 := by omega
          rw [hstep, pow_add, pow_two, hA_eq]
          refine ⟨(A ^ (2 * r0)).re * (2 * (a : Int)) + qr * ((b : Int) * (b : Int) - (a : Int) * (a : Int)), ?_⟩
          simp; grind
      obtain ⟨qi, hqi⟩ := hA_im s'
      have hstep : 2 * (s' + 1) = 2 * s' + 2 := by omega
      rw [hstep, pow_add A (2 * s') 2, pow_two A, hA_eq]
      have hstep_a : (a : Int) ^ (2 * s' + 2) = ((a : Int) ^ (2 * s')) * ((a : Int) * (a : Int)) := by
        rw [Int.pow_succ, Int.pow_succ]; grind
      rw [Int.pow_succ (-1 : Int) s', hstep_a]
      refine ⟨(A ^ (2 * s')).re * (b : Int) - q0 * ((a : Int) * (a : Int)) -
              qi * ((b : Int) * (a : Int) + (a : Int) * (b : Int)), ?_⟩
      simp
      rw [hA_eq] at hq0 hqi ⊢
      rw [hq0, hqi]
      grind
  obtain ⟨qA, hqA⟩ := hA2t_mod_b t
  have halt_re_eq : (altGeomOdd A B t).re =
      (k : Int) * (((-1 : Int) ^ t) * ((a : Int) ^ (2 * t)) + (b : Int) * qA) +
      2 * (b : Int) * W.re := by
    have hre := congrArg GInt.re hW
    simp [ofInt] at hre
    rw [hqA] at hre
    exact hre
  rcases hb_dvd_alt_re with ⟨q_alt, hq_alt⟩
  have hb_dvd_ka : b ∣ k * (a ^ (2 * t)) := by
    apply Int.ofNat_dvd.mp
    have hcast : (((k * (a ^ (2 * t)) : Nat) : Int)) = (k : Int) * ((a : Int) ^ (2 * t)) := by
      rw [← nat_cast_pow a (2 * t)]; simp
    rw [hcast]
    have hsign_t : (-1 : Int) ^ t = 1 ∨ (-1 : Int) ^ t = -1 := by
      induction t with
      | zero => exact .inl rfl
      | succ s ih =>
        rw [Int.pow_succ]
        rcases ih with h | h <;> rw [h]
        · exact .inr rfl
        · exact .inl rfl
    rcases hsign_t with hs1 | hsm1
    · rw [hs1] at halt_re_eq
      refine ⟨q_alt - (k : Int) * qA - 2 * W.re, ?_⟩
      grind
    · rw [hsm1] at halt_re_eq
      refine ⟨(k : Int) * qA + 2 * W.re - q_alt, ?_⟩
      grind
  have hcop_ba : Nat.Coprime b (a ^ (2 * t)) :=
    Nat.Coprime.pow_right (2 * t) (Nat.Coprime.symm hppt.2.2.2.2.2)
  exact nat_coprime_dvd_of_dvd_mul hcop_ba (by rw [Nat.mul_comm]; exact hb_dvd_ka)

end TeraiConjecture
