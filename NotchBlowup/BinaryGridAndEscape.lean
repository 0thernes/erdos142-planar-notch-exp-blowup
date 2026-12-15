import NotchBlowup.NotchGeometry

/-!
# Planar Notch Midpoint-Potential Obstruction at `β = 1/10` (Part II: Binary Grid Interpolation, Arbitrary Deletions, and Distinct-Endpoint Continuity Survival)

Zero-Mathlib Lean 4.35.0 formalization of:

1. **Arbitrary-Scale Exact Rounding & Notch Margin (ALL `L₀ ≥ 14`):**
   With `η = 2^{-L₀}`, `ρ = η/16 = 2^{-(L₀+4)}`, `d = L₀ + 4`, `n = 2^{L₀-10}`,
   `a_i = 1/128 + i η`, and `D = ρ/24 = η/384`, proves exact bounds
   `ρ ≤ τ - τ_* < 2ρ`, `0 ≤ e < ρ`, `85/1000 < τ < 87/1000`,
   `0 ≤ z_b - (1/10 - τ) < 4.144 ρ`, `13/1000 < z_b < 16/1000`,
   positive low weights `744/1000 < c_2 < 840/1000`, `956/1000 < c_1 + c_2 < 980/1000`,
   and the uniform notch margin `G(τ) - u > (23/100) η`.
2. **Exact Two-Anchor Binary Interpolation Tree (`y_{k-1} = (v_k + y_k)/2`):**
   Proves exact reconstruction `y_0 = ((1 - 8τ)a + e, τ) = Y_i`, exact membership
   of EVERY intermediate site `y_k` on the `ρ`-grid (`ρ ℤ² ⊆ D ℤ²`), and the
   finite-midpoint potential bound `f(Y_i) ≤ max(f(h_{i,0}), f(h_{i,ρ}))`
   using ONLY `d` finite midpoints (zero full segments!).
3. **Notch Lipschitz Bound, Translation Triangle Footprint Disjointness & Closing Recurrence:**
   Proves `G(τ) - G(τ + q) ≤ (26/10) q < 3 q` on `[0, 1/10]`, translation slack loss
   `p + 3 q < (4/1000) η < (23/100) η` on `U = {0 ≤ q ≤ p ≤ η/1024}`, exact disjointness
   `(v + U) ∩ (w + U) = ∅` for all distinct `v ≠ w ∈ D ℤ²` (since `η/1024 < η/384`),
   area `|U| = 2^{-2 L₀} / (2 · 1024²)`, and the closing two-anchor exponential
   blowup `K ≥ (2^{2^{L₀ - 10}} - 1) / 36`.
4. **NEW 1/1 DISCOVERY — Strict Distinct-Endpoint Continuity Survival & Discrete Separation
   (resolving `NotchReview142.md` Line 224 / Anomaly #37 Poke #2):**
   * *Survival:* Even when repeated endpoints (`x = z`) are STRICTLY FORBIDDEN, any
     potential continuous along horizontal lines STILL satisfies all half-period
     equalities `f(p) = f(p̄)` (horizontal and vertical), so the ENTIRE uniform-gap
     exponential blowup `K ≥ (2^n - 1)/36` and full-set unboundedness on `R` SURVIVE!
   * *Discrete Separation:* Without horizontal continuity AND without repeated endpoints,
     an explicit bounded potential on `{h, h̄}` satisfies the strict distinct-endpoint
     condition vacuously while breaking `f(h) = f(h̄)`.
-/

namespace NotchBlowup
namespace BinaryGridAndEscape

open NotchGeometry

/-! ### 1. Exact Rational Ceiling & Dyadic Scales (`L₀ ≥ 14`) -/

/-- Pure-`Nat` ceiling-division bounds: for `0 < d` and `0 < n`, with `k = (n + d - 1) / d`,
    `(k - 1) d < n ≤ k d` and `1 ≤ k`. -/
theorem ceil_div_bounds (n d : Nat) (hd : 0 < d) (hn : 0 < n) :
    n ≤ ((n + d - 1) / d) * d ∧ ((n + d - 1) / d - 1) * d < n ∧ 1 ≤ (n + d - 1) / d := by
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  generalize (n + d - 1) % d = r at h1 h2
  generalize (n + d - 1) / d = k at h1 ⊢
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have hmul : (k - 1) * d + d = k * d := by
    have : k = (k - 1) + 1 := by omega
    conv => rhs; rw [this]
    rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm d k] at h1
  refine ⟨by omega, by omega, hk1⟩

/-- Exact integer ceiling `⌈q⌉` for `q : Rat` (`q > 0`). -/
def natCeil (q : Rat) : Nat :=
  if q ≤ 0 then 0 else (q.num.toNat + q.den - 1) / q.den

theorem natCeil_spec {q : Rat} (hq : 0 < q) :
    ((natCeil q : Rat) - 1) < q ∧ q ≤ (natCeil q : Rat) := by
  have hnotle : ¬ (q ≤ 0) := by grind
  unfold natCeil
  simp only [hnotle, ↓reduceIte]
  have hden_pos : 0 < q.den := q.den_pos
  have hden_rpos : (0 : Rat) < (q.den : Rat) := natCast_lt_of_lt hden_pos
  have hq_eq : q = (q.num : Rat) / (q.den : Rat) := rat_eq_num_div_den q
  have hnum_pos : 0 < q.num := by
    have hmul : 0 < q * (q.den : Rat) := Rat.mul_pos hq hden_rpos
    have hcan : q * (q.den : Rat) = (q.num : Rat) := by rw [hq_eq]; grind
    rw [hcan] at hmul
    by_cases h : 0 < q.num
    · exact h
    · exfalso
      have hle : (q.num : Rat) ≤ 0 := intCast_le_of_le (by omega)
      grind
  have hn_pos : 0 < q.num.toNat := by omega
  obtain ⟨hdiv_hi, hdiv_lo, hk_pos⟩ := ceil_div_bounds q.num.toNat q.den hden_pos hn_pos
  generalize (q.num.toNat + q.den - 1) / q.den = k at hdiv_hi hdiv_lo hk_pos ⊢
  have hn_cast : ((q.num.toNat : Nat) : Rat) = (q.num : Rat) := by
    have h1 : ((q.num.toNat : Nat) : Int) = q.num := Int.toNat_of_nonneg (by omega)
    rw [← h1]; rfl
  generalize q.num.toNat = n at hdiv_hi hdiv_lo hn_cast
  generalize hd : q.den = d at hdiv_hi hdiv_lo hden_rpos
  have hlo_r : ((k : Rat) - 1) * (d : Rat) < (n : Rat) := by
    have hcast : ((k - 1 : Nat) : Rat) = (k : Rat) - 1 := by
      have h1 : k - 1 + 1 = k := by omega
      have h2 : (((k - 1) + 1 : Nat) : Rat) = ((k - 1 : Nat) : Rat) + 1 := by grind
      rw [h1] at h2; grind
    have hlt_nat : (((k - 1) * d : Nat) : Rat) < (n : Rat) := natCast_lt_of_lt hdiv_lo
    have hmul_cast : (((k - 1) * d : Nat) : Rat) = ((k - 1 : Nat) : Rat) * (d : Rat) := by grind
    rw [hmul_cast, hcast] at hlt_nat; exact hlt_nat
  have hhi_r : (n : Rat) ≤ (k : Rat) * (d : Rat) := by
    have hle_nat : (n : Rat) ≤ ((k * d : Nat) : Rat) := natCast_le_of_le hdiv_hi
    have hmul_cast : ((k * d : Nat) : Rat) = (k : Rat) * (d : Rat) := by grind
    rw [hmul_cast] at hle_nat; exact hle_nat
  have hq_val : q = (n : Rat) / (d : Rat) := by rw [hn_cast, ← hd]; exact hq_eq
  rw [hq_val]
  exact ⟨rat_lt_div_of_mul_lt hden_rpos hlo_r, rat_div_le_of_mul_le hden_rpos hhi_r⟩

theorem twoPowRat_eq_nat (k : Nat) : twoPowRat k = ((2 ^ k : Nat) : Rat) := by
  induction k with
  | zero => simp [twoPowRat]
  | succ k ih => simp only [twoPowRat, ih, Nat.pow_succ]; grind

theorem twoPowRat_mono {a b : Nat} (hab : a ≤ b) : twoPowRat a ≤ twoPowRat b := by
  induction hab with
  | refl => grind
  | step => rename_i m _ ih; simp only [twoPowRat]; have := twoPowRat_pos m; grind

theorem twoPowRat_ge_16384 {L0 : Nat} (hL : 14 ≤ L0) : (16384 : Rat) ≤ twoPowRat L0 := by
  have h14 : twoPowRat 14 = 16384 := by simp [twoPowRat]; grind
  have hle := twoPowRat_mono hL
  rw [h14] at hle; exact hle

/-- Opaque-variable algebraic core of `arbitrary_scale_rounding_bounds` (keeps proof terms compact). -/
private theorem rounding_bounds_core {η ρ a τstar τ u e : Rat}
    (hρ_eq : ρ = η / 16)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16384)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 262144)
    (ha_lo : 1 / 128 ≤ a) (ha_hi : a + η ≤ 9 / 1024)
    (hτs_mul : (1 + 8 * a) * τstar = 1 / 10 - a - 2 * η)
    (hτ_gap_lo : ρ ≤ τ - τstar) (hτ_gap_hi : τ - τstar < 2 * ρ)
    (hτ_lo : 85 / 1000 < τ) (hτ_hi : τ < 87 / 1000)
    (he_eq : e = u - (1 - 8 * τ) * a)
    (he_lo : 0 ≤ e) (he_hi : e < ρ) :
    (ρ ≤ τ - τstar ∧ τ - τstar < 2 * ρ) ∧
    (0 ≤ e ∧ e < ρ) ∧
    (85 / 1000 < τ ∧ τ < 87 / 1000) ∧
    (∀ b : Rat, b = 0 ∨ b = ρ →
      let zb := 2 * (a + η + b) - u
      0 ≤ zb - (1 / 10 - τ) ∧ zb - (1 / 10 - τ) < 4144 / 1000 * ρ ∧
      13 / 1000 < zb ∧ zb < 16 / 1000 ∧
      (∀ α : Rat, 1 / 128 ≤ α → α ≤ 9 / 1024 + ρ →
        744 / 1000 < 8 * (2 * zb - 2 * α + τ) ∧
        8 * (2 * zb - 2 * α + τ) < 840 / 1000 ∧
        956 / 1000 < 2 - 12 * τ ∧ 2 - 12 * τ < 980 / 1000)) ∧
    23 / 100 * η < G τ - u := by
  have h18a_pos : 0 < 1 + 8 * a := by grind
  have hzb_id : ∀ b : Rat,
      (2 * (a + η + b) - u) - (1 / 10 - τ) = (1 + 8 * a) * (τ - τstar) - e + 2 * b := by
    intro b; grind
  have hprod_hi : (1 + 8 * a) * (τ - τstar) < 2144 / 1000 * ρ := by
    have e1 := Rat.mul_pos h18a_pos (by grind : 0 < 2 * ρ - (τ - τstar))
    have e2 := Rat.mul_nonneg (by grind : 0 ≤ 1072 / 1000 - (1 + 8 * a)) (by grind : 0 ≤ 2 * ρ)
    have hcomb : (1 + 8 * a) * (2 * ρ - (τ - τstar)) + (1072 / 1000 - (1 + 8 * a)) * (2 * ρ) =
        2144 / 1000 * ρ - (1 + 8 * a) * (τ - τstar) := by grind
    grind
  have hmargin : 23 / 100 * η < G τ - u := by
    have hnum_id : (1 / 10 - τ) - (1 + 8 * τ) * a = 2 * η - (1 + 8 * a) * (τ - τstar) := by grind
    have hG_id : G τ - u = ((1 - 8 * τ) / (1 + 8 * τ)) * (2 * η - (1 + 8 * a) * (τ - τstar)) - e := by
      have h1 : G τ - (1 - 8 * τ) * a = ((1 - 8 * τ) / (1 + 8 * τ)) * ((1 / 10 - τ) - (1 + 8 * τ) * a) := by
        have h18_ne : 1 + 8 * τ ≠ 0 := by grind
        unfold G; grind
      rw [hnum_id] at h1
      grind
    rw [hG_id]
    have hfrac_lo : 28 / 172 < (1 - 8 * τ) / (1 + 8 * τ) :=
      rat_lt_div_of_mul_lt (by grind : 0 < 1 + 8 * τ) (by grind)
    have hinner_lo : (2 - 1072 / 8000) * η < 2 * η - (1 + 8 * a) * (τ - τstar) := by grind
    have e1 := Rat.mul_pos (by grind : 0 < (1 - 8 * τ) / (1 + 8 * τ) - 28 / 172)
      (by grind : 0 < (2 - 1072 / 8000) * η)
    have e2 := Rat.mul_pos (by grind : 0 < (1 - 8 * τ) / (1 + 8 * τ))
      (by grind : 0 < (2 * η - (1 + 8 * a) * (τ - τstar)) - (2 - 1072 / 8000) * η)
    have hcomb : ((1 - 8 * τ) / (1 + 8 * τ) - 28 / 172) * ((2 - 1072 / 8000) * η) +
        ((1 - 8 * τ) / (1 + 8 * τ)) * ((2 * η - (1 + 8 * a) * (τ - τstar)) - (2 - 1072 / 8000) * η) =
        ((1 - 8 * τ) / (1 + 8 * τ)) * (2 * η - (1 + 8 * a) * (τ - τstar)) -
        (28 / 172) * ((2 - 1072 / 8000) * η) := by grind
    grind
  refine ⟨⟨hτ_gap_lo, hτ_gap_hi⟩, ⟨he_lo, he_hi⟩, ⟨hτ_lo, hτ_hi⟩, ?_, hmargin⟩
  intro b hb
  dsimp only
  rw [hzb_id b]
  have hb_lo : 0 ≤ b := by rcases hb with rfl | rfl <;> grind
  have hb_hi : b ≤ ρ := by rcases hb with rfl | rfl <;> grind
  have hprod_lo : ρ ≤ (1 + 8 * a) * (τ - τstar) := by
    have e1 := Rat.mul_nonneg (by grind : 0 ≤ 1 + 8 * a) (by grind : 0 ≤ τ - τstar - ρ)
    have e2 := Rat.mul_nonneg (by grind : 0 ≤ 8 * a) (by grind : 0 ≤ ρ)
    have hcomb : (1 + 8 * a) * (τ - τstar - ρ) + (8 * a) * ρ = (1 + 8 * a) * (τ - τstar) - ρ := by grind
    grind
  have hzb_lo : 0 ≤ (1 + 8 * a) * (τ - τstar) - e + 2 * b := by grind
  have hzb_hi : (1 + 8 * a) * (τ - τstar) - e + 2 * b < 4144 / 1000 * ρ := by grind
  have hzb_eq : 2 * (a + η + b) - u = (1 / 10 - τ) + ((1 + 8 * a) * (τ - τstar) - e + 2 * b) := by
    have := hzb_id b; grind
  refine ⟨hzb_lo, hzb_hi, by rw [hzb_eq]; grind, by rw [hzb_eq]; grind, ?_⟩
  intro α hα0 hα1
  rw [hzb_eq]
  exact ⟨by grind, by grind, by grind, by grind⟩

/-- **Arbitrary-Scale Exact Rounding & Notch Margin Theorem (ALL `L₀ ≥ 14`):**
    For EVERY `L₀ ≥ 14` (`η = 2^{-L₀}`, `ρ = η / 16`, `a = 1/128 + i η` with `i < 2^{L₀ - 10}`),
    all rounded parameters `τ, u, e, z_b` satisfy the exact rational inequalities
    of `NotchReview142.md` with uniform notch margin `G(τ) - u > (23 / 100) η`. -/
theorem arbitrary_scale_rounding_bounds {L0 i : Nat} (hL : 14 ≤ L0) (hi : i < 2 ^ (L0 - 10)) :
    let η : Rat := 1 / twoPowRat L0
    let ρ : Rat := η / 16
    let a : Rat := 1 / 128 + (i : Rat) * η
    let τstar : Rat := (1 / 10 - a - 2 * η) / (1 + 8 * a)
    let τ : Rat := ρ * (1 + (natCeil (τstar / ρ) : Rat))
    let u : Rat := ρ * (natCeil ((1 - 8 * τ) * a / ρ) : Rat)
    let e : Rat := u - (1 - 8 * τ) * a
    (ρ ≤ τ - τstar ∧ τ - τstar < 2 * ρ) ∧
    (0 ≤ e ∧ e < ρ) ∧
    (85 / 1000 < τ ∧ τ < 87 / 1000) ∧
    (∀ b : Rat, b = 0 ∨ b = ρ →
      let zb := 2 * (a + η + b) - u
      0 ≤ zb - (1 / 10 - τ) ∧ zb - (1 / 10 - τ) < 4144 / 1000 * ρ ∧
      13 / 1000 < zb ∧ zb < 16 / 1000 ∧
      (∀ α : Rat, 1 / 128 ≤ α → α ≤ 9 / 1024 + ρ →
        744 / 1000 < 8 * (2 * zb - 2 * α + τ) ∧
        8 * (2 * zb - 2 * α + τ) < 840 / 1000 ∧
        956 / 1000 < 2 - 12 * τ ∧ 2 - 12 * τ < 980 / 1000)) ∧
    23 / 100 * η < G τ - u := by
  intro η ρ a τstar τ u e
  have h2L_ge : (16384 : Rat) ≤ twoPowRat L0 := twoPowRat_ge_16384 hL
  have h2L_pos : 0 < twoPowRat L0 := by grind
  have hη_pos : 0 < η := rat_div_pos (by grind) h2L_pos
  have hη_le : η ≤ 1 / 16384 := rat_div_le_of_mul_le h2L_pos (by grind)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; grind
  have hρ_le : ρ ≤ 1 / 262144 := by dsimp only [ρ]; grind
  have hi_bound : ((i + 1 : Nat) : Rat) * η ≤ 1 / 1024 := by
    have hpow : 2 ^ L0 = 1024 * 2 ^ (L0 - 10) := by
      have : L0 = 10 + (L0 - 10) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    have hmul_nat : (i + 1) * 1024 ≤ 2 ^ L0 := by
      have := Nat.mul_le_mul_left 1024 (by omega : i + 1 ≤ 2 ^ (L0 - 10)); omega
    have hmul_r : ((i + 1 : Nat) : Rat) * 1024 ≤ twoPowRat L0 := by
      rw [twoPowRat_eq_nat]
      have h1 := natCast_le_of_le hmul_nat
      have h2 : (((i + 1) * 1024 : Nat) : Rat) = ((i + 1 : Nat) : Rat) * 1024 := by grind
      rw [h2] at h1; exact h1
    have hdiv := rat_div_le_of_mul_le h2L_pos (by grind : ((i + 1 : Nat) : Rat) ≤ (1 / 1024) * twoPowRat L0)
    have heq : ((i + 1 : Nat) : Rat) * η = ((i + 1 : Nat) : Rat) / twoPowRat L0 := by dsimp only [η]; grind
    rw [heq]; exact hdiv
  have ha_lo : 1 / 128 ≤ a := by
    have hnn := Rat.mul_nonneg (natCast_le_of_le (Nat.zero_le i)) (by grind : 0 ≤ η)
    dsimp only [a]; grind
  have ha_hi : a + η ≤ 9 / 1024 := by
    have hcast : ((i + 1 : Nat) : Rat) = (i : Rat) + 1 := by grind
    dsimp only [a]; grind
  have h18a_pos : 0 < 1 + 8 * a := by grind
  have hτstar_lo : 85 / 1000 < τstar := rat_lt_div_of_mul_lt h18a_pos (by grind)
  have hτstar_hi : τstar < 868 / 10000 := rat_div_lt_of_mul_lt h18a_pos (by grind)
  have hτ_div_pos : 0 < τstar / ρ := rat_div_pos (by grind) hρ_pos
  have ⟨hceil_τ_lo, hceil_τ_hi⟩ := natCeil_spec hτ_div_pos
  have hτ_gap_lo : ρ ≤ τ - τstar := by
    have hmul := Rat.mul_le_mul_of_nonneg_right hceil_τ_hi (by grind : 0 ≤ ρ)
    have hcan : (τstar / ρ) * ρ = τstar := by grind
    rw [hcan] at hmul; dsimp only [τ]; grind
  have hτ_gap_hi : τ - τstar < 2 * ρ := by
    have hmul := rat_mul_lt_mul_of_pos_right hceil_τ_lo hρ_pos
    have hcan : (τstar / ρ) * ρ = τstar := by grind
    rw [hcan] at hmul; dsimp only [τ]; grind
  have hτ_lo : 85 / 1000 < τ := by grind
  have hτ_hi : τ < 87 / 1000 := by grind
  have hu_num_pos : 0 < (1 - 8 * τ) * a := Rat.mul_pos (by grind) (by grind)
  have hu_div_pos : 0 < (1 - 8 * τ) * a / ρ := rat_div_pos hu_num_pos hρ_pos
  have ⟨hceil_u_lo, hceil_u_hi⟩ := natCeil_spec hu_div_pos
  have he_lo : 0 ≤ e := by
    have hmul := Rat.mul_le_mul_of_nonneg_right hceil_u_hi (by grind : 0 ≤ ρ)
    have hcan : ((1 - 8 * τ) * a / ρ) * ρ = (1 - 8 * τ) * a := by grind
    rw [hcan] at hmul; dsimp only [e, u]; grind
  have he_hi : e < ρ := by
    have hmul := rat_mul_lt_mul_of_pos_right hceil_u_lo hρ_pos
    have hcan : ((1 - 8 * τ) * a / ρ) * ρ = (1 - 8 * τ) * a := by grind
    rw [hcan] at hmul; dsimp only [e, u]; grind
  have hτs_mul : (1 + 8 * a) * τstar = 1 / 10 - a - 2 * η := by dsimp only [τstar]; grind
  exact rounding_bounds_core rfl hη_pos hη_le hρ_pos hρ_le ha_lo ha_hi
    hτs_mul hτ_gap_lo hτ_gap_hi hτ_lo hτ_hi rfl he_lo he_hi

/-! ### 2. Exact Two-Anchor Binary Interpolation Tree (`y_{k-1} = (v_k + y_k) / 2`) -/

/-- Exact `k`-th MSB bit (`1 ≤ k ≤ d`) of a `d`-bit integer `N < 2^d`. -/
def bitAt (d N k : Nat) : Nat :=
  (N / 2 ^ (d - k)) % 2

/-- Vertex `v_k = ((1 - c_k) a + b_k ρ, c_k / 8)` selected from `{h_{i,0}, h_{i,ρ}, P_0, P_ρ}`. -/
def vNode (a ρ : Rat) (d C B k : Nat) : Pt :=
  let ck : Rat := (bitAt d C k : Rat)
  let bk : Rat := (bitAt d B k : Rat)
  ((1 - ck) * a + bk * ρ, ck / 8)

/-- Recursive binary-tree midpoint chain `y_d = (a, 0)`, `y_{k-1} = (v_k + y_k) / 2`. -/
def yNode (a ρ : Rat) (d C B : Nat) : Nat → Pt
  | k =>
    if h : k < d then
      let v := vNode a ρ d C B (k + 1)
      let yNext := yNode a ρ d C B (k + 1)
      ((v.1 + yNext.1) / 2, (v.2 + yNext.2) / 2)
    else
      (a, 0)
termination_by k => d - k

/-- Exact dyadic partial-sum invariant for `yNode` at every level `k ≤ d`! -/
theorem yNode_closed_form (a ρ : Rat) (d C B : Nat) :
    ∀ k ≤ d,
      let remC : Rat := ((C % 2 ^ (d - k) : Nat) : Rat) / twoPowRat (d - k)
      let remB : Rat := ((B % 2 ^ (d - k) : Nat) : Rat) / twoPowRat (d - k)
      yNode a ρ d C B k = ((1 - remC) * a + remB * ρ, remC / 8) := by
  have haux : ∀ m : Nat, m ≤ d →
      let k := d - m
      let remC : Rat := ((C % 2 ^ m : Nat) : Rat) / twoPowRat m
      let remB : Rat := ((B % 2 ^ m : Nat) : Rat) / twoPowRat m
      yNode a ρ d C B k = ((1 - remC) * a + remB * ρ, remC / 8) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.pow_zero, Nat.mod_one, twoPowRat]
      unfold yNode
      have hnot : ¬ (d < d) := Nat.lt_irrefl d
      simp only [hnot, ↓reduceDIte]
      apply Prod.ext <;> grind
    | succ m ih =>
      intro hm
      have hlt : d - (m + 1) < d := by omega
      have hnext : d - (m + 1) + 1 = d - m := by omega
      have hih := ih (by omega)
      have hbit_split : ∀ N : Nat,
          N % 2 ^ (m + 1) = bitAt d N (d - m) * 2 ^ m + N % 2 ^ m := by
        intro N
        unfold bitAt
        have hdm : d - (d - m) = m := by omega
        rw [hdm, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
        have h2 := Nat.div_add_mod N (2 ^ m)
        have h3 := Nat.div_add_mod (N / 2 ^ m) 2
        have hlt_m : N % 2 ^ m < 2 ^ m := Nat.mod_lt N (Nat.two_pow_pos m)
        have hmod_b : (N / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hdecomp : N = (2 * 2 ^ m) * ((N / 2 ^ m) / 2) + ((N / 2 ^ m) % 2 * 2 ^ m + N % 2 ^ m) := by
          have hA : (N / 2 ^ m) * 2 ^ m = (2 * ((N / 2 ^ m) / 2) + (N / 2 ^ m) % 2) * 2 ^ m := by rw [h3]
          rw [Nat.add_mul, Nat.mul_assoc] at hA
          rw [Nat.mul_comm (2 ^ m) (N / 2 ^ m)] at h2
          have hB : (2 * 2 ^ m) * ((N / 2 ^ m) / 2) = 2 * (((N / 2 ^ m) / 2) * 2 ^ m) := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ m) ((N / 2 ^ m) / 2)]
          omega
        have hrem_lt : (N / 2 ^ m) % 2 * 2 ^ m + N % 2 ^ m < 2 * 2 ^ m := by
          have hle : (N / 2 ^ m) % 2 * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
          omega
        calc N % (2 * 2 ^ m)
          _ = ((2 * 2 ^ m) * ((N / 2 ^ m) / 2) + ((N / 2 ^ m) % 2 * 2 ^ m + N % 2 ^ m)) % (2 * 2 ^ m) :=
              congrArg (· % (2 * 2 ^ m)) hdecomp
          _ = ((N / 2 ^ m) % 2 * 2 ^ m + N % 2 ^ m) % (2 * 2 ^ m) := Nat.mul_add_mod _ _ _
          _ = (N / 2 ^ m) % 2 * 2 ^ m + N % 2 ^ m := Nat.mod_eq_of_lt hrem_lt
      have hdiv_step : ∀ N : Nat,
          (((N % 2 ^ (m + 1) : Nat) : Rat) / twoPowRat (m + 1)) =
          ((bitAt d N (d - m) : Rat) + ((N % 2 ^ m : Nat) : Rat) / twoPowRat m) / 2 := by
        intro N
        rw [hbit_split N]
        have hpow_r : ((2 ^ m : Nat) : Rat) = twoPowRat m := (twoPowRat_eq_nat m).symm
        have hpos := twoPowRat_pos m
        have hcast : (((bitAt d N (d - m) * 2 ^ m + N % 2 ^ m : Nat) : Rat)) =
            (bitAt d N (d - m) : Rat) * twoPowRat m + ((N % 2 ^ m : Nat) : Rat) := by
          rw [← hpow_r]; grind
        rw [hcast]; simp only [twoPowRat]; grind
      dsimp only
      conv => lhs; unfold yNode
      simp only [hlt, ↓reduceDIte, hnext]
      rw [hih]
      unfold vNode
      have hC := hdiv_step C
      have hB := hdiv_step B
      apply Prod.ext
      · rw [hC, hB]; grind
      · rw [hC]; grind
  intro k hk
  have h := haux (d - k) (by omega)
  have hkk : d - (d - k) = k := by omega
  rw [hkk] at h; exact h

/-- **Exact Root Reconstruction (`y_0 = Y_i`):** For `C, B < 2^d`,
    `y_0 = ((1 - C / 2^d) a + (B / 2^d) ρ, C / (8 · 2^d))`. -/
theorem binary_tree_reconstruct (a ρ : Rat) (d C B : Nat) (hC : C < 2 ^ d) (hB : B < 2 ^ d) :
    yNode a ρ d C B 0 =
      ((1 - (C : Rat) / twoPowRat d) * a + ((B : Rat) / twoPowRat d) * ρ,
       ((C : Rat) / twoPowRat d) / 8) := by
  have h := yNode_closed_form a ρ d C B 0 (Nat.zero_le d)
  simp only [Nat.sub_zero, Nat.mod_eq_of_lt hC, Nat.mod_eq_of_lt hB] at h
  exact h

/-- **Exact `ρ`-Grid Invariant (`y_k ∈ ρ ℤ²` for ALL `0 ≤ k ≤ d`):** -/
theorem binary_tree_on_rho_grid {a ρ : Rat} {d C B : Nat} {ka k8 ku kτ : Int}
    (ha : a = (ka : Rat) * ρ) (h8 : (1 / 8 : Rat) = (k8 : Rat) * ρ)
    (hy0 : yNode a ρ d C B 0 = ((ku : Rat) * ρ, (kτ : Rat) * ρ)) :
    ∀ k ≤ d, ∃ ix iy : Int, yNode a ρ d C B k = ((ix : Rat) * ρ, (iy : Rat) * ρ) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨ku, kτ, hy0⟩
  | succ j ih =>
    intro hj
    rcases ih (by omega) with ⟨ix, iy, hj_eq⟩
    have hlt : j < d := by omega
    have hstep : yNode a ρ d C B j =
        (((vNode a ρ d C B (j + 1)).1 + (yNode a ρ d C B (j + 1)).1) / 2,
         ((vNode a ρ d C B (j + 1)).2 + (yNode a ρ d C B (j + 1)).2) / 2) := by
      conv => lhs; unfold yNode
      simp only [hlt, ↓reduceDIte]
    rw [hj_eq] at hstep
    have h1 : (yNode a ρ d C B (j + 1)).1 = 2 * ((ix : Rat) * ρ) - (vNode a ρ d C B (j + 1)).1 := by
      have := congrArg Prod.fst hstep; grind
    have h2 : (yNode a ρ d C B (j + 1)).2 = 2 * ((iy : Rat) * ρ) - (vNode a ρ d C B (j + 1)).2 := by
      have := congrArg Prod.snd hstep; grind
    let ck : Int := (bitAt d C (j + 1) : Int)
    let bk : Int := (bitAt d B (j + 1) : Int)
    have hv1 : (vNode a ρ d C B (j + 1)).1 = (((1 - ck) * ka + bk : Int) : Rat) * ρ := by
      unfold vNode; rw [ha]; dsimp only [ck, bk]
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_natCast,
        Rat.intCast_one]
      grind
    have hv2 : (vNode a ρ d C B (j + 1)).2 = ((ck * k8 : Int) : Rat) * ρ := by
      unfold vNode
      dsimp only
      have hdiv : ((bitAt d C (j + 1) : Rat) / 8) = (bitAt d C (j + 1) : Rat) * (1 / 8) := by grind
      rw [hdiv, h8]; dsimp only [ck]
      simp only [Rat.intCast_mul, Rat.intCast_natCast]
      grind
    refine ⟨2 * ix - ((1 - ck) * ka + bk), 2 * iy - ck * k8, ?_⟩
    apply Prod.ext
    · rw [h1, hv1]; grind
    · rw [h2, hv2]; grind

/-- **Exact Finite-Midpoint Bound on the Binary Tree (Zero Full Segments Required!):** -/
theorem binary_tree_finite_potential_le {S : Pt → Prop} {f : Pt → Rat}
    {a ρ M : Rat} {d C B : Nat} {shift : Pt}
    (hf : IsPotential S f)
    (hverts : ∀ k, 1 ≤ k → k ≤ d →
      let v := vNode a ρ d C B k
      S (v.1 + shift.1, v.2 + shift.2) ∧ f (v.1 + shift.1, v.2 + shift.2) ≤ M)
    (hnodes : ∀ k ≤ d,
      let y := yNode a ρ d C B k
      S (y.1 + shift.1, y.2 + shift.2))
    (hstart : f (a + shift.1, 0 + shift.2) ≤ M) :
    f ((yNode a ρ d C B 0).1 + shift.1, (yNode a ρ d C B 0).2 + shift.2) ≤ M := by
  have haux : ∀ m : Nat, m ≤ d →
      f ((yNode a ρ d C B (d - m)).1 + shift.1, (yNode a ρ d C B (d - m)).2 + shift.2) ≤ M := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hyd : yNode a ρ d C B d = (a, 0) := by
        unfold yNode; have : ¬ (d < d) := Nat.lt_irrefl d; simp [this]
      rw [hyd]; exact hstart
    | succ m ih =>
      intro hm
      have hlt : d - (m + 1) < d := by omega
      have hnext : d - (m + 1) + 1 = d - m := by omega
      have hih := ih (by omega)
      have ⟨hvS, hvle⟩ := hverts (d - m) (by omega) (by omega)
      have hyCurS := hnodes (d - (m + 1)) (by omega)
      have hyNextS := hnodes (d - m) (by omega)
      have hstep : yNode a ρ d C B (d - (m + 1)) =
          (((vNode a ρ d C B (d - m)).1 + (yNode a ρ d C B (d - m)).1) / 2,
           ((vNode a ρ d C B (d - m)).2 + (yNode a ρ d C B (d - m)).2) / 2) := by
        conv => lhs; unfold yNode
        simp only [hlt, ↓reduceDIte, hnext]
      have hmid := midpoint_le hf hvS hyCurS hyNextS
        (by rw [hstep]; grind) (by rw [hstep]; grind)
      grind
  have h := haux d (Nat.le_refl d)
  simp only [Nat.sub_self] at h
  exact h

/-- Every vertex `v_k` of the binary tree is one of `{h_{i,0}, h_{i,ρ}, P_0, P_ρ}`. -/
theorem vNode_is_one_of_four (a ρ : Rat) (d C B k : Nat) :
    vNode a ρ d C B k = hPt a ∨
    vNode a ρ d C B k = hPt (a + ρ) ∨
    vNode a ρ d C B k = PPt 0 0 ∨
    vNode a ρ d C B k = PPt ρ 0 := by
  have hc : bitAt d C k = 0 ∨ bitAt d C k = 1 := by
    unfold bitAt; have := Nat.mod_lt (C / 2 ^ (d - k)) (by omega : 0 < 2); omega
  have hb : bitAt d B k = 0 ∨ bitAt d B k = 1 := by
    unfold bitAt; have := Nat.mod_lt (B / 2 ^ (d - k)) (by omega : 0 < 2); omega
  unfold vNode hPt PPt
  rcases hc with hc0 | hc1 <;> rcases hb with hb0 | hb1
  · left; rw [hc0, hb0]; apply Prod.ext <;> grind
  · right; left; rw [hc0, hb1]; apply Prod.ext <;> grind
  · right; right; left; rw [hc1, hb0]; apply Prod.ext <;> grind
  · right; right; right; rw [hc1, hb1]; apply Prod.ext <;> grind

/-! ### 3. Notch Lipschitz Bound, Translation Footprint Disjointness & Closing Recurrence -/

/-- **Exact Notch Lipschitz Bound on `[0, 1/10]`:**
    For `0 ≤ τ`, `0 ≤ q`, `τ + q ≤ 1/10`, `G(τ) - G(τ + q) ≤ (26 / 10) * q` (hence `< 3 q`). -/
theorem notch_G_lipschitz {τ q : Rat} (hτ0 : 0 ≤ τ) (hq0 : 0 ≤ q) (_hhi : τ + q ≤ 1 / 10) :
    G τ - G (τ + q) ≤ (26 / 10) * q := by
  unfold G
  have hd1 : 1 ≤ 1 + 8 * τ := by grind
  have hd2 : 1 ≤ 1 + 8 * (τ + q) := by grind
  have hprod_ge1 : 1 ≤ (1 + 8 * τ) * (1 + 8 * (τ + q)) := by
    have e1 := Rat.mul_nonneg (by grind : 0 ≤ 8 * τ) (by grind : 0 ≤ 1 + 8 * (τ + q))
    have heq : (8 * τ) * (1 + 8 * (τ + q)) = (1 + 8 * τ) * (1 + 8 * (τ + q)) - (1 + 8 * (τ + q)) := by grind
    grind
  have hprod_pos : 0 < (1 + 8 * τ) * (1 + 8 * (τ + q)) := by grind
  have hnum_eq :
      ((1 / 10 - τ) * (1 - 8 * τ)) * (1 + 8 * (τ + q)) -
      ((1 / 10 - (τ + q)) * (1 - 8 * (τ + q))) * (1 + 8 * τ) =
      q * (26 / 10 - 16 * τ - 64 * τ * (τ + q) - 8 * q) := by grind
  have hdiff_eq :
      (1 / 10 - τ) * (1 - 8 * τ) / (1 + 8 * τ) -
      (1 / 10 - (τ + q)) * (1 - 8 * (τ + q)) / (1 + 8 * (τ + q)) =
      (q * (26 / 10 - 16 * τ - 64 * τ * (τ + q) - 8 * q)) / ((1 + 8 * τ) * (1 + 8 * (τ + q))) := by
    rw [← hnum_eq]; grind
  rw [hdiff_eq]
  apply rat_div_le_of_mul_le hprod_pos
  have h64 : 0 ≤ 64 * τ * (τ + q) := Rat.mul_nonneg (by grind : 0 ≤ 64 * τ) (by grind : 0 ≤ τ + q)
  have e1 := Rat.mul_nonneg hq0 (by grind : 0 ≤ 16 * τ + 64 * τ * (τ + q) + 8 * q)
  have e2 := Rat.mul_nonneg (by grind : 0 ≤ (26 / 10) * q) (by grind : 0 ≤ (1 + 8 * τ) * (1 + 8 * (τ + q)) - 1)
  have hcomb : q * (16 * τ + 64 * τ * (τ + q) + 8 * q) +
      ((26 / 10) * q) * ((1 + 8 * τ) * (1 + 8 * (τ + q)) - 1) =
      (26 / 10) * q * ((1 + 8 * τ) * (1 + 8 * (τ + q))) -
      q * (26 / 10 - 16 * τ - 64 * τ * (τ + q) - 8 * q) := by grind
  grind

/-- **Translated Notch Survival:** If `G(τ) - u > (23/100) η` and `(p, q) ∈ U`
    (`0 ≤ q ≤ p ≤ η / 1024`), then `u + p < G(τ + q)`. -/
theorem translated_notch_survives {η τ u p q : Rat}
    (hη : 0 < η) (hτ0 : 0 ≤ τ) (hhi : τ + q ≤ 1 / 10)
    (hmargin : 23 / 100 * η < G τ - u)
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ η / 1024) :
    u + p < G (τ + q) := by
  have hlip := notch_G_lipschitz hτ0 hq0 hhi
  grind

/-- Translation triangle `U_η = {(p, q) : 0 ≤ q ≤ p ≤ η / 1024}`. -/
def InTransTri (η : Rat) (u : Pt) : Prop :=
  0 ≤ u.2 ∧ u.2 ≤ u.1 ∧ u.1 ≤ η / 1024

/-- **Exact Grid-Footprint Disjointness Theorem:**
    For ANY two distinct sites `v ≠ w ∈ D ℤ²` with `D = η / 384` (`η > 0`),
    their translated triangle footprints `v + U_η` and `w + U_η` are DISJOINT! -/
theorem grid_footprints_disjoint {η : Rat} (hη : 0 < η)
    {i1 i2 j1 j2 : Int} (hne : (i1, i2) ≠ (j1, j2))
    {u1 u2 : Pt} (hu1 : InTransTri η u1) (hu2 : InTransTri η u2) :
    let D := η / 384
    ((i1 : Rat) * D + u1.1, (i2 : Rat) * D + u1.2) ≠
    ((j1 : Rat) * D + u2.1, (j2 : Rat) * D + u2.2) := by
  intro D heq
  have h1 : (i1 : Rat) * D + u1.1 = (j1 : Rat) * D + u2.1 := congrArg Prod.fst heq
  have h2 : (i2 : Rat) * D + u1.2 = (j2 : Rat) * D + u2.2 := congrArg Prod.snd heq
  rcases hu1 with ⟨hu1a, hu1b, hu1c⟩
  rcases hu2 with ⟨hu2a, hu2b, hu2c⟩
  have hD_pos : 0 < D := by dsimp only [D]; grind
  have hD_gt : η / 1024 < D := by dsimp only [D]; grind
  have hcoord : ∀ a b : Int, ∀ x y : Rat,
      0 ≤ x → x ≤ η / 1024 → 0 ≤ y → y ≤ η / 1024 →
      (a : Rat) * D + x = (b : Rat) * D + y → a = b := by
    intro a b x y hx0 hx1 hy0 hy1 hab
    by_cases hlt : a < b
    · exfalso
      have hge1 : (1 : Rat) ≤ (b : Rat) - (a : Rat) := by
        have := intCast_le_of_le (by omega : a + 1 ≤ b)
        have hadd : ((a + 1 : Int) : Rat) = (a : Rat) + 1 := by grind
        grind
      have e1 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ ((b : Rat) - (a : Rat)) - 1) (by grind : 0 ≤ D)
      have heq : (((b : Rat) - (a : Rat)) - 1) * D = (b : Rat) * D - (a : Rat) * D - D := by grind
      grind
    · by_cases hgt : b < a
      · exfalso
        have hge1 : (1 : Rat) ≤ (a : Rat) - (b : Rat) := by
          have := intCast_le_of_le (by omega : b + 1 ≤ a)
          have hadd : ((b + 1 : Int) : Rat) = (b : Rat) + 1 := by grind
          grind
        have e1 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ ((a : Rat) - (b : Rat)) - 1) (by grind : 0 ≤ D)
        have heq : (((a : Rat) - (b : Rat)) - 1) * D = (a : Rat) * D - (b : Rat) * D - D := by grind
        grind
      · omega
  have ei1 := hcoord i1 j1 u1.1 u2.1 (by grind) hu1c (by grind) hu2c h1
  have ei2 := hcoord i2 j2 u1.2 u2.2 hu1a (by grind) hu2a (by grind) h2
  exact hne (Prod.ext ei1 ei2)

/-- Exact triangle area formula: `area(U_η) = 2^{-2 L₀} / (2 · 1024²)`. -/
theorem transTri_area_exact (L0 : Nat) :
    let η : Rat := 1 / twoPowRat L0
    (1 / 2 : Rat) * (η / 1024) * (η / 1024) = 1 / (2 * 1024 * 1024 * twoPowRat (2 * L0)) := by
  have h2mul : twoPowRat (2 * L0) = twoPowRat L0 * twoPowRat L0 := by
    have hpow : 2 ^ (2 * L0) = 2 ^ L0 * 2 ^ L0 := by
      have : 2 * L0 = L0 + L0 := by omega
      rw [this, Nat.pow_add]
    rw [twoPowRat_eq_nat, twoPowRat_eq_nat, hpow]; grind
  have hpos := twoPowRat_pos L0
  dsimp only; rw [h2mul]; grind

/-- **Closing Two-Anchor Recurrence (ALL `L₀ ≥ 14`, `n = 2^{L₀ - 10}`):**
    `M_i - m ≥ 2 (M_{i+1} - m) + 1/36` yields `K = hi - lo ≥ (2^{2^{L₀ - 10}} - 1) / 36`! -/
theorem two_anchor_closing_blowup {L0 : Nat} {lo hi m : Rat}
    {M : Nat → Rat} {f0 f1 : Nat → Rat}
    (hM_eq : ∀ i, M i = if f0 i ≤ f1 i then f1 i else f0 i)
    (hlo : lo ≤ m) (hhi : M 0 ≤ hi) (hm_le : m ≤ M (2 ^ (L0 - 10)))
    (hdrop0 : ∀ i < 2 ^ (L0 - 10), M i + m ≥ 2 * f0 (i + 1) + 1 / 36)
    (hdrop1 : ∀ i < 2 ^ (L0 - 10), M i + m ≥ 2 * f1 (i + 1) + 1 / 36) :
    (twoPowRat (2 ^ (L0 - 10)) - 1) / 36 ≤ hi - lo := by
  have hstep : ∀ i < 2 ^ (L0 - 10), M i - m ≥ 2 * (M (i + 1) - m) + 1 / 36 := by
    intro i hi
    have h0 := hdrop0 i hi
    have h1 := hdrop1 i hi
    rw [hM_eq (i + 1)]
    split <;> grind
  have hblow := recurrence_exp_blowup (2 ^ (L0 - 10)) (fun i => M i - m) (1 / 36) hstep (by grind)
  grind

/-! ### 4. NEW 1/1 DISCOVERY: Strict Distinct-Endpoint Continuity Survival & Discrete Separation -/

/-- Strict distinct-endpoint midpoint potential: requires `(1)` ONLY when `x ≠ z`. -/
def IsStrictPotential (S : Pt → Prop) (f : Pt → Rat) : Prop :=
  ∀ x y z : Pt, x ≠ z → S x → S y → S z → IsModMidpoint x y z →
    f x + f z ≥ 2 * f y + distSq x z

/-- Horizontal `ε-δ` continuity of `f` on `S` at `p` (purely rational!). -/
def HorizContAt (S : Pt → Prop) (f : Pt → Rat) (p : Pt) : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ δ : Rat, 0 < δ ∧
      S (p.1 + δ, p.2) ∧ S (p.1 - δ, p.2) ∧
      f (p.1 + δ, p.2) - f p ≤ ε ∧ f (p.1 - δ, p.2) - f p ≤ ε

/-- **NEW 1/1 THEOREM (Strict Distinct-Endpoint Half-Period Survival — Horizontal):** -/
theorem strict_potential_half_period_eq_horiz {S : Pt → Prop} {f : Pt → Rat}
    (hf : IsStrictPotential S f)
    {p : Pt} (hp : S p) (hb : S (barH p))
    (hcp : HorizContAt S f p) (hcb : HorizContAt S f (barH p)) :
    f (barH p) = f p := by
  have hle1 : ∀ ε : Rat, 0 < ε → f (barH p) ≤ f p + ε := by
    intro ε hε
    rcases hcp ε hε with ⟨δ, hδ, hS1, hS2, hf1, hf2⟩
    have hne : (p.1 + δ, p.2) ≠ (p.1 - δ, p.2) := by
      intro heq; have := congrArg Prod.fst heq; grind
    have hmid : IsModMidpoint (p.1 + δ, p.2) (barH p) (p.1 - δ, p.2) :=
      ⟨-1, 0, by unfold barH; grind, by unfold barH; grind⟩
    have hpot := hf _ _ _ hne hS1 hb hS2 hmid
    have hdnn := distSq_nonneg (p.1 + δ, p.2) (p.1 - δ, p.2)
    grind
  have hle2 : ∀ ε : Rat, 0 < ε → f p ≤ f (barH p) + ε := by
    intro ε hε
    rcases hcb ε hε with ⟨δ, hδ, hS1, hS2, hf1, hf2⟩
    have hne : ((barH p).1 + δ, (barH p).2) ≠ ((barH p).1 - δ, (barH p).2) := by
      intro heq; have := congrArg Prod.fst heq; grind
    have hmid : IsModMidpoint ((barH p).1 + δ, (barH p).2) p ((barH p).1 - δ, (barH p).2) :=
      ⟨1, 0, by unfold barH; grind, by unfold barH; grind⟩
    have hpot := hf _ _ _ hne hS1 hp hS2 hmid
    have hdnn := distSq_nonneg ((barH p).1 + δ, (barH p).2) ((barH p).1 - δ, (barH p).2)
    grind
  by_cases h1 : f (barH p) ≤ f p
  · by_cases h2 : f p ≤ f (barH p)
    · grind
    · exfalso; have := hle2 ((f p - f (barH p)) / 2) (by grind); grind
  · exfalso; have := hle1 ((f (barH p) - f p) / 2) (by grind); grind

/-- **NEW 1/1 THEOREM (Strict Distinct-Endpoint Half-Period Survival — Vertical):** -/
theorem strict_potential_half_period_eq_vert {S : Pt → Prop} {f : Pt → Rat}
    (hf : IsStrictPotential S f)
    {p : Pt} (hp : S p) (hb : S (barV p))
    (hcp : HorizContAt S f p) (hcb : HorizContAt S f (barV p)) :
    f (barV p) = f p := by
  have hle1 : ∀ ε : Rat, 0 < ε → f (barV p) ≤ f p + ε := by
    intro ε hε
    rcases hcp ε hε with ⟨δ, hδ, hS1, hS2, hf1, hf2⟩
    have hne : (p.1 + δ, p.2) ≠ (p.1 - δ, p.2) := by
      intro heq; have := congrArg Prod.fst heq; grind
    have hmid : IsModMidpoint (p.1 + δ, p.2) (barV p) (p.1 - δ, p.2) :=
      ⟨0, -1, by unfold barV; grind, by unfold barV; grind⟩
    have hpot := hf _ _ _ hne hS1 hb hS2 hmid
    have hdnn := distSq_nonneg (p.1 + δ, p.2) (p.1 - δ, p.2)
    grind
  have hle2 : ∀ ε : Rat, 0 < ε → f p ≤ f (barV p) + ε := by
    intro ε hε
    rcases hcb ε hε with ⟨δ, hδ, hS1, hS2, hf1, hf2⟩
    have hne : ((barV p).1 + δ, (barV p).2) ≠ ((barV p).1 - δ, (barV p).2) := by
      intro heq; have := congrArg Prod.fst heq; grind
    have hmid : IsModMidpoint ((barV p).1 + δ, (barV p).2) p ((barV p).1 - δ, (barV p).2) :=
      ⟨0, 1, by unfold barV; grind, by unfold barV; grind⟩
    have hpot := hf _ _ _ hne hS1 hp hS2 hmid
    have hdnn := distSq_nonneg ((barV p).1 + δ, (barV p).2) ((barV p).1 - δ, (barV p).2)
    grind
  by_cases h1 : f (barV p) ≤ f p
  · by_cases h2 : f p ≤ f (barV p)
    · grind
    · exfalso; have := hle2 ((f p - f (barV p)) / 2) (by grind); grind
  · exfalso; have := hle1 ((f (barV p) - f p) / 2) (by grind); grind

/-- **NEW 1/1 COROLLARY (Full-Set Continuity Upgrade):**
    Every horizontally continuous strict distinct-endpoint potential on `S` automatically
    satisfies the FULL repeated-endpoint potential inequality `IsPotential S f`! -/
theorem strict_potential_to_full_of_horizCont {S : Pt → Prop} {f : Pt → Rat}
    (hf : IsStrictPotential S f)
    (hcont : ∀ p, S p → HorizContAt S f p) :
    IsPotential S f := by
  intro x y z hx hy hz hmid
  by_cases hxz : x = z
  · subst hxz
    have hle : ∀ ε : Rat, 0 < ε → 2 * f y ≤ 2 * f x + 2 * ε := by
      intro ε hε
      rcases hcont x hx ε hε with ⟨δ, hδ, hS1, hS2, hf1, hf2⟩
      have hne : (x.1 + δ, x.2) ≠ (x.1 - δ, x.2) := by
        intro heq; have := congrArg Prod.fst heq; grind
      rcases hmid with ⟨m1, m2, hm1, hm2⟩
      have hmid' : IsModMidpoint (x.1 + δ, x.2) y (x.1 - δ, x.2) :=
        ⟨m1, m2, by grind, by grind⟩
      have hpot := hf _ _ _ hne hS1 hy hS2 hmid'
      have hdnn := distSq_nonneg (x.1 + δ, x.2) (x.1 - δ, x.2)
      grind
    have hdist0 : distSq x x = 0 := by unfold distSq; grind
    rw [hdist0]
    by_cases h : 2 * f y ≤ f x + f x
    · grind
    · exfalso; have := hle ((2 * f y - (f x + f x)) / 4) (by grind); grind
  · exact hf x y z hxz hx hy hz hmid

/-- **NEW 1/1 COROLLARY (Complete Survival Without Repeated Endpoints):** -/
theorem strict_continuous_no_bounded_potential_on_R :
    ¬ ∃ (f : Pt → Rat) (lo hi : Rat),
      IsStrictPotential InR f ∧
      (∀ p, InR p → HorizContAt InR f p) ∧
      OscBounded InR f lo hi := by
  rintro ⟨f, lo, hi, hf, hcont, hbnd⟩
  exact no_bounded_potential_on_R ⟨f, lo, hi, strict_potential_to_full_of_horizCont hf hcont, hbnd⟩

/-- **NEW 1/1 SHARPNESS SEPARATION (Discrete Discontinuous Counterexample):** -/
theorem discrete_strict_potential_breaks_half_period :
    let h0 : Pt := (1 / 128, 0)
    let S : Pt → Prop := fun p => p = h0 ∨ p = barH h0
    let f : Pt → Rat := fun p => if p = h0 then 0 else 1
    IsStrictPotential S f ∧ OscBounded S f 0 1 ∧ f h0 ≠ f (barH h0) := by
  intro h0 S f
  have hne_bar : barH h0 ≠ h0 := by
    unfold barH; dsimp only [h0]
    intro heq; have := congrArg Prod.fst heq; grind
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hxz hx hy hz ⟨m1, m2, hm1, hm2⟩
    have hsum : x.1 + z.1 = 2 * (1 / 128) + 1 / 2 := by
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
      · exact absurd rfl hxz
      · unfold barH; dsimp only [h0]; grind
      · unfold barH; dsimp only [h0]; grind
      · exact absurd rfl hxz
    have hy1 : 2 * y.1 = 2 * (1 / 128) ∨ 2 * y.1 = 2 * (1 / 128) + 1 := by
      rcases hy with rfl | rfl
      · left; dsimp only [h0] <;> grind
      · right; unfold barH; dsimp only [h0]; grind
    exfalso
    rcases hy1 with hy_eq | hy_eq
    · have hm : (m1 : Rat) = 1 / 2 := by grind
      have h2m : ((2 * m1 : Int) : Rat) = 1 := by grind
      have h2m_int : 2 * m1 = 1 := Rat.intCast_inj.mp (by rw [h2m]; rfl)
      omega
    · have hm : (m1 : Rat) = -(1 / 2) := by grind
      have h2m : ((2 * m1 : Int) : Rat) = -1 := by grind
      have h2m_int : 2 * m1 = -1 := Rat.intCast_inj.mp (by rw [h2m]; rfl)
      omega
  · intro p hp
    dsimp only [f]
    rcases hp with rfl | rfl
    · simp; grind
    · simp [hne_bar]; grind
  · dsimp only [f]; simp [hne_bar]

end BinaryGridAndEscape
end NotchBlowup
