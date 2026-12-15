/-!
# Planar Notch Midpoint-Potential Obstruction at `β = 1/10` (Part I: Geometry & Uniform-Gap Exponential Blowup)

Zero-Mathlib Lean 4.35.0 formalization of the Elsholtz–Roth Definition 5.1 planar
notch obstruction at `β = 1/10` (`NotchReview142.md`), using exact rational
arithmetic (`Rat`):

1. **Exact Region Definitions (`L`, `H`, `N`, `R = L ∪ H ∪ N`)** and the literal
   midpoint potential condition `(1)` modulo `ℤ²`:
   `f(x) + f(z) ≥ 2 f(y) + ‖x - z‖₂²` whenever `x + z ≡ 2y (mod ℤ²)`.
2. **Half-Period & Bounded-Segment Convexity Rules:** Pure exact-rational proof
   that half-period copies have equal potential (`f(p) = f(p̄)`) and that every
   bounded midpoint-convex potential satisfies `f((1-θ)p + θq) ≤ (1-θ)f(p) + θf(q)`
   on full segments and triangles for all `θ ∈ [0, 1] ∩ ℚ`.
3. **Common Cyclic Comparisons, Low Bridge (`P_b`), and High Bridge (`Z`):**
   Universal proofs for all `a ∈ [7/1000, 9/1000]`, `0 ≤ g ≤ 1/10000`, `0 ≤ b ≤ 1/10000`
   that `f(A), f(B), f(A'), f(D_1), f(D_2), f(P_b), f(Z) ≤ f(h)`.
4. **Uniform-Gap & Multiplicatively Reduced Notch Exponential Blowup:**
   For ALL `g ≥ 0`, `0 ≤ λ ≤ 1`, `0 < η ≤ 1/10000` with `g + (1 - λ) ≤ η`, and ANY
   `n : Nat` with `n * η ≤ 1/500` (in particular `n = ⌊0.002 / η⌋`), every bounded
   potential on `S_{g,λ}` satisfies `K = hi - lo ≥ (2^n - 1) / 36`.
5. **Full-Set Obstruction:** No bounded midpoint potential exists on all of `R`.
-/

namespace NotchBlowup
namespace NotchGeometry

/-! ### 0. Self-Contained Exact `Rat` Order Helpers -/

theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  have h1 : q = Rat.divInt q.num q.den := by
    cases q with
    | mk' n d hnz hred =>
      change Rat.mk' n d hnz hred = mkRat n d
      unfold mkRat Rat.normalize
      simp [hnz, hred]
  conv => lhs; rw [h1, Rat.divInt_eq_div]
  rfl

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (by have := Rat.inv_pos.mpr hb; grind)

theorem rat_div_le_of_mul_le {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h (by have := Rat.inv_pos.mpr hb; grind : 0 ≤ b⁻¹)
  have hcan : c * b * b⁻¹ = c := by grind
  rw [hcan] at h1; rw [Rat.div_def]; exact h1

theorem rat_le_div_of_mul_le {a b c : Rat} (hb : 0 < b) (h : c * b ≤ a) : c ≤ a / b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h (by have := Rat.inv_pos.mpr hb; grind : 0 ≤ b⁻¹)
  have hcan : c * b * b⁻¹ = c := by grind
  rw [hcan] at h1; rw [Rat.div_def]; exact h1

theorem rat_div_lt_of_mul_lt {a b c : Rat} (hb : 0 < b) (h : a < c * b) : a / b < c := by
  have h1 : 0 < (c * b - a) * b⁻¹ := Rat.mul_pos (by grind) (Rat.inv_pos.mpr hb)
  have hcan : (c * b - a) * b⁻¹ = c - a / b := by grind
  rw [hcan] at h1; grind

theorem rat_lt_div_of_mul_lt {a b c : Rat} (hb : 0 < b) (h : c * b < a) : c < a / b := by
  have h1 : 0 < (a - c * b) * b⁻¹ := Rat.mul_pos (by grind) (Rat.inv_pos.mpr hb)
  have hcan : (a - c * b) * b⁻¹ = a / b - c := by grind
  rw [hcan] at h1; grind

theorem rat_mul_lt_mul_of_pos_right {a b c : Rat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h1 := Rat.mul_pos (by grind : 0 < b - a) hc
  have heq : (b - a) * c = b * c - a * c := by grind
  rw [heq] at h1; grind

theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 := Rat.mul_pos hc (by grind : 0 < b - a)
  have heq : c * (b - a) = c * b - c * a := by grind
  rw [heq] at h1; grind

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have h3 := Rat.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    rw [h4] at h3; exact h3

theorem rat_le_of_mul_nonneg {a b : Rat} (hb : 0 < b) (h : 0 ≤ a * b) : 0 ≤ a := by
  have h1 := Rat.mul_nonneg h (by have := Rat.inv_pos.mpr hb; grind : 0 ≤ b⁻¹)
  have hcan : a * b * b⁻¹ = a := by grind
  rw [hcan] at h1; exact h1

theorem rat_lt_of_mul_pos {a b : Rat} (hb : 0 < b) (h : 0 < a * b) : 0 < a := by
  have h1 := Rat.mul_pos h (Rat.inv_pos.mpr hb)
  have hcan : a * b * b⁻¹ = a := by grind
  rw [hcan] at h1; exact h1

theorem natCast_le_of_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  induction h with
  | refl => grind
  | step =>
    rename_i m _ ih
    have hsucc : ((Nat.succ m : Nat) : Rat) = (m : Rat) + 1 := by grind
    grind

theorem natCast_lt_of_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  have hle := natCast_le_of_le (Nat.succ_le_of_lt h)
  have hsucc : ((a + 1 : Nat) : Rat) = (a : Rat) + 1 := by grind
  grind

theorem intCast_nonneg_of_nonneg {a : Int} (h : 0 ≤ a) : (0 : Rat) ≤ (a : Rat) := by
  have heq : (a.toNat : Int) = a := Int.toNat_of_nonneg h
  have hcast : ((a.toNat : Nat) : Rat) = (a : Rat) := by rw [← heq]; rfl
  rw [← hcast]
  exact natCast_le_of_le (Nat.zero_le a.toNat)

theorem intCast_le_of_le {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hnn := intCast_nonneg_of_nonneg (by omega : 0 ≤ b - a)
  have hsub : ((b - a : Int) : Rat) = (b : Rat) - (a : Rat) := by grind
  rw [hsub] at hnn; grind

theorem intCast_lt_of_lt {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := by
  have hle := intCast_le_of_le (by omega : a + 1 ≤ b)
  have hadd : ((a + 1 : Int) : Rat) = (a : Rat) + 1 := by grind
  grind

/-! ### 1. Exact Planar Notch Geometry (`β = 1/10`) -/

abbrev Pt := Rat × Rat

/-- Horizontal half-period translate `(s + 1/2, t)`. -/
def barH (p : Pt) : Pt := (p.1 + 1 / 2, p.2)

/-- Vertical half-period translate `(s, t + 1/2)`. -/
def barV (p : Pt) : Pt := (p.1, p.2 + 1 / 2)

/-- Notch boundary curve `G(τ) = (1/10 - τ)(1 - 8τ) / (1 + 8τ)`. -/
def G (τ : Rat) : Rat :=
  (1 / 10 - τ) * (1 - 8 * τ) / (1 + 8 * τ)

/-- First low half `L₀ ⊂ [0, 1/2) × [0, 1/4)`. -/
def InL0 (p : Pt) : Prop :=
  0 ≤ p.2 ∧ p.2 < 1 / 4 ∧ 0 ≤ p.1 ∧ p.1 < 1 / 2 ∧
  p.2 - 3 / 20 ≤ p.1 ∧ p.1 < p.2 + 1 / 10

/-- Second low half `L₁ = L₀ + (1/2, 0)`. -/
def InL1 (p : Pt) : Prop :=
  InL0 (p.1 - 1 / 2, p.2)

/-- Full low piece `L = L₀ ∪ L₁`. -/
def InL (p : Pt) : Prop :=
  InL0 p ∨ InL1 p

/-- High piece `H` (with optional bottom gap `g ≥ 0`: `t ≥ 1/4 + g`). -/
def InH_gap (g : Rat) (p : Pt) : Prop :=
  1 / 4 + g ≤ p.2 ∧ p.2 < 3 / 4 ∧ 0 ≤ p.1 ∧ p.2 - 2 / 5 ≤ p.1 ∧ p.1 < 1 / 2

def InH (p : Pt) : Prop := InH_gap 0 p

/-- Notch piece `N` with multiplicative factor `λ ∈ [0, 1]` and cutoff `τ < tauMax`. -/
def InN_scaled (lam tauMax : Rat) (p : Pt) : Prop :=
  let τ := p.2 - 1 / 2
  0 ≤ τ ∧ τ < tauMax ∧ 0 ≤ p.1 ∧ p.1 < lam * G τ

def InN (p : Pt) : Prop := InN_scaled 1 (1 / 10) p

/-- Full Definition 5.1 planar notch domain `R = L ∪ H ∪ N`. -/
def InR (p : Pt) : Prop := InL p ∨ InH p ∨ InN p

/-- Uniformly thinned family `S_{g, λ}` retaining `L`, `H` above `1/4 + g`, and `λ`-scaled notch on `[0, 9/100)`. -/
def InUniformFamily (g lam : Rat) (p : Pt) : Prop :=
  InL p ∨ InH_gap g p ∨ InN_scaled lam (9 / 100) p

/-- Modular midpoint relation `x + z = 2 y (mod ℤ²)`. -/
def IsModMidpoint (x y z : Pt) : Prop :=
  ∃ m1 m2 : Int,
    x.1 + z.1 = 2 * y.1 + (m1 : Rat) ∧
    x.2 + z.2 = 2 * y.2 + (m2 : Rat)

/-- Squared Euclidean distance `‖x - z‖₂²`. -/
def distSq (x z : Pt) : Rat :=
  (x.1 - z.1) * (x.1 - z.1) + (x.2 - z.2) * (x.2 - z.2)

/-- Literal Elsholtz–Roth midpoint potential inequality (1) on retained set `S`. -/
def IsPotential (S : Pt → Prop) (f : Pt → Rat) : Prop :=
  ∀ x y z : Pt, S x → S y → S z → IsModMidpoint x y z →
    f x + f z ≥ 2 * f y + distSq x z

/-- Bounded oscillation `lo ≤ f(p) ≤ hi` on `S` (giving `K ≤ hi - lo`). -/
def OscBounded (S : Pt → Prop) (f : Pt → Rat) (lo hi : Rat) : Prop :=
  ∀ p : Pt, S p → lo ≤ f p ∧ f p ≤ hi

/-! ### 2. Elementary Midpoint, Half-Period, and Convexity Rules -/

theorem distSq_nonneg (x z : Pt) : 0 ≤ distSq x z := by
  unfold distSq
  have h1 := rat_sq_nonneg (x.1 - z.1)
  have h2 := rat_sq_nonneg (x.2 - z.2)
  grind

theorem modMidpoint_le {S : Pt → Prop} {f : Pt → Rat} (hf : IsPotential S f)
    {x y z : Pt} (hx : S x) (hy : S y) (hz : S z) (hm : IsModMidpoint x y z) :
    2 * f y ≤ f x + f z := by
  have h1 := hf x y z hx hy hz hm
  have h2 := distSq_nonneg x z
  grind

theorem midpoint_le {S : Pt → Prop} {f : Pt → Rat} (hf : IsPotential S f)
    {x y z : Pt} (hx : S x) (hy : S y) (hz : S z)
    (h1 : x.1 + z.1 = 2 * y.1) (h2 : x.2 + z.2 = 2 * y.2) :
    2 * f y ≤ f x + f z :=
  modMidpoint_le hf hx hy hz ⟨0, 0, by grind, by grind⟩

/-- Repeated-endpoint horizontal half-period invariance: `f(s + 1/2, t) = f(s, t)`. -/
theorem half_period_eq_horiz {S : Pt → Prop} {f : Pt → Rat} (hf : IsPotential S f)
    {p : Pt} (hp : S p) (hb : S (barH p)) : f (barH p) = f p := by
  have h1 : 2 * f (barH p) ≤ f p + f p :=
    modMidpoint_le hf hp hb hp ⟨-1, 0, by unfold barH; grind, by unfold barH; grind⟩
  have h2 : 2 * f p ≤ f (barH p) + f (barH p) :=
    modMidpoint_le hf hb hp hb ⟨1, 0, by unfold barH; grind, by unfold barH; grind⟩
  grind

/-- Repeated-endpoint vertical half-period invariance: `f(s, t + 1/2) = f(s, t)`. -/
theorem half_period_eq_vert {S : Pt → Prop} {f : Pt → Rat} (hf : IsPotential S f)
    {p : Pt} (hp : S p) (hb : S (barV p)) : f (barV p) = f p := by
  have h1 : 2 * f (barV p) ≤ f p + f p :=
    modMidpoint_le hf hp hb hp ⟨0, -1, by unfold barV; grind, by unfold barV; grind⟩
  have h2 : 2 * f p ≤ f (barV p) + f (barV p) :=
    modMidpoint_le hf hb hp hb ⟨0, 1, by unfold barV; grind, by unfold barV; grind⟩
  grind

/-- Convex combination `(1 - θ) p + θ q`. -/
def segPt (p q : Pt) (θ : Rat) : Pt :=
  ((1 - θ) * p.1 + θ * q.1, (1 - θ) * p.2 + θ * q.2)

/-- Natural power `2^k` as a `Rat`. -/
def twoPowRat : Nat → Rat
  | 0 => 1
  | k + 1 => 2 * twoPowRat k

theorem twoPowRat_pos (k : Nat) : 0 < twoPowRat k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [twoPowRat]; grind

theorem twoPowRat_ge_one (k : Nat) : (1 : Rat) ≤ twoPowRat k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [twoPowRat]; grind

theorem nat_lt_twoPowRat (k : Nat) : (k : Rat) < twoPowRat k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hge1 := twoPowRat_ge_one k
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    simp only [twoPowRat]
    grind

/-- Exact rational Archimedes property for `2^k`: for any `ε > 0` and `B`,
    there exists `k : Nat` with `B < 2^k * ε`. -/
theorem exists_twoPowRat_mul_gt {ε B : Rat} (hε : 0 < ε) :
    ∃ k : Nat, B < twoPowRat k * ε := by
  let q := B / ε
  have hq_le : q ≤ (q.num.toNat : Rat) := by
    have hden_pos : (0 : Rat) < (q.den : Rat) := natCast_lt_of_lt q.den_pos
    have hden_ge1 : (1 : Rat) ≤ (q.den : Rat) := natCast_le_of_le q.den_pos
    have hq_eq : q = (q.num : Rat) / (q.den : Rat) := rat_eq_num_div_den q
    by_cases hnn : 0 ≤ q.num
    · have hcast : (q.num.toNat : Rat) = (q.num : Rat) := by
        have h1 : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg hnn
        rw [← h1]; rfl
      rw [hcast]
      conv => lhs; rw [hq_eq]
      have hnum_nn : (0 : Rat) ≤ (q.num : Rat) := intCast_nonneg_of_nonneg hnn
      have hmul : (q.num : Rat) ≤ (q.num : Rat) * (q.den : Rat) := by
        have h1 := Rat.mul_nonneg hnum_nn (by grind : (0 : Rat) ≤ (q.den : Rat) - 1)
        have heq : (q.num : Rat) * ((q.den : Rat) - 1) = (q.num : Rat) * (q.den : Rat) - (q.num : Rat) := by grind
        rw [heq] at h1; grind
      exact rat_div_le_of_mul_le hden_pos hmul
    · have hnum_lt : (q.num : Rat) < 0 := intCast_lt_of_lt (by omega)
      have hq_neg : q < 0 := by
        rw [hq_eq]
        exact rat_div_lt_of_mul_lt hden_pos (by grind)
      have hnn2 : (0 : Rat) ≤ (q.num.toNat : Rat) := natCast_le_of_le (Nat.zero_le _)
      grind
  refine ⟨q.num.toNat, ?_⟩
  have hlt : q < twoPowRat q.num.toNat := by
    have := nat_lt_twoPowRat q.num.toNat; grind
  have hmul := rat_mul_lt_mul_of_pos_right hlt hε
  have hqmul : q * ε = B := by dsimp only [q]; grind
  rw [hqmul] at hmul; exact hmul

/-- **Bounded-Segment Convexity Theorem:** On any full segment `[p, q] ⊆ S`,
    every bounded midpoint potential satisfies `f((1-θ)p + θq) ≤ (1-θ)f(p) + θf(q)`. -/
theorem convex_seg_le_of_bounded {S : Pt → Prop} {f : Pt → Rat} {lo hi : Rat}
    (hf : IsPotential S f) (hb : OscBounded S f lo hi)
    {p q : Pt} (hseg : ∀ θ : Rat, 0 ≤ θ → θ ≤ 1 → S (segPt p q θ))
    {θ : Rat} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    f (segPt p q θ) ≤ (1 - θ) * f p + θ * f q := by
  let err (t : Rat) : Rat := f (segPt p q t) - ((1 - t) * f p + t * f q)
  have hstep : ∀ t : Rat, 0 ≤ t → t ≤ 1 →
      ∃ t' : Rat, 0 ≤ t' ∧ t' ≤ 1 ∧ 2 * err t ≤ err t' := by
    intro t ht0 ht1
    by_cases hhalf : 2 * t ≤ 1
    · refine ⟨2 * t, by grind, by grind, ?_⟩
      have hmid := midpoint_le hf (hseg 0 (by grind) (by grind)) (hseg t ht0 ht1)
        (hseg (2 * t) (by grind) (by grind))
        (by unfold segPt; grind) (by unfold segPt; grind)
      have hp0 : segPt p q 0 = p := by unfold segPt; apply Prod.ext <;> grind
      rw [hp0] at hmid
      dsimp only [err]; grind
    · refine ⟨2 * t - 1, by grind, by grind, ?_⟩
      have hmid := midpoint_le hf (hseg (2 * t - 1) (by grind) (by grind)) (hseg t ht0 ht1)
        (hseg 1 (by grind) (by grind))
        (by unfold segPt; grind) (by unfold segPt; grind)
      have hq1 : segPt p q 1 = q := by unfold segPt; apply Prod.ext <;> grind
      rw [hq1] at hmid
      dsimp only [err]; grind
  have herr_bnd : ∀ t : Rat, 0 ≤ t → t ≤ 1 → err t ≤ hi - lo := by
    intro t ht0 ht1
    have hft := hb _ (hseg t ht0 ht1)
    have hfp := hb p (by
      have hp0 : segPt p q 0 = p := by unfold segPt; apply Prod.ext <;> grind
      rw [← hp0]; exact hseg 0 (by grind) (by grind))
    have hfq := hb q (by
      have hq1 : segPt p q 1 = q := by unfold segPt; apply Prod.ext <;> grind
      rw [← hq1]; exact hseg 1 (by grind) (by grind))
    have hconv_lo : lo ≤ (1 - t) * f p + t * f q := by
      have e1 := Rat.mul_nonneg (by grind : 0 ≤ 1 - t) (by grind : 0 ≤ f p - lo)
      have e2 := Rat.mul_nonneg ht0 (by grind : 0 ≤ f q - lo)
      have hsum : (1 - t) * (f p - lo) + t * (f q - lo) = ((1 - t) * f p + t * f q) - lo := by grind
      grind
    dsimp only [err]; grind
  have hiter : ∀ k : Nat, ∀ t : Rat, 0 ≤ t → t ≤ 1 →
      twoPowRat k * err t ≤ hi - lo := by
    intro k
    induction k with
    | zero => intro t ht0 ht1; simp only [twoPowRat, Rat.one_mul]; exact herr_bnd t ht0 ht1
    | succ k ih =>
      intro t ht0 ht1
      rcases hstep t ht0 ht1 with ⟨t', ht'0, ht'1, hle⟩
      have hih := ih t' ht'0 ht'1
      have hpos := twoPowRat_pos k
      have hmul := Rat.mul_le_mul_of_nonneg_left hle (by grind : 0 ≤ twoPowRat k)
      have hassoc : (2 * twoPowRat k) * err t = twoPowRat k * (2 * err t) := by grind
      simp only [twoPowRat]; rw [hassoc]; grind
  by_cases hle : err θ ≤ 0
  · dsimp only [err] at hle; grind
  · exfalso
    have hpos : 0 < err θ := by grind
    rcases exists_twoPowRat_mul_gt (B := hi - lo) hpos with ⟨k, hk⟩
    have hbound := hiter k θ h0 h1
    grind

/-- **Bounded-Triangle Upper Bound:** On any convex triangle `conv(p, q, r) ⊆ S`,
    if `f(p), f(q), f(r) ≤ M`, then `f(w1 p + w2 q + w3 r) ≤ M`. -/
theorem convex_tri_le_of_bounded {S : Pt → Prop} {f : Pt → Rat} {lo hi M : Rat}
    (hf : IsPotential S f) (hb : OscBounded S f lo hi)
    {p q r : Pt}
    (htri : ∀ u1 u2 u3 : Rat, 0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → u1 + u2 + u3 = 1 →
      S (u1 * p.1 + u2 * q.1 + u3 * r.1, u1 * p.2 + u2 * q.2 + u3 * r.2))
    (hfp : f p ≤ M) (hfq : f q ≤ M) (hfr : f r ≤ M)
    {w1 w2 w3 : Rat} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hsum : w1 + w2 + w3 = 1) :
    f (w1 * p.1 + w2 * q.1 + w3 * r.1, w1 * p.2 + w2 * q.2 + w3 * r.2) ≤ M := by
  by_cases hw12 : w1 + w2 = 0
  · have hpt : (w1 * p.1 + w2 * q.1 + w3 * r.1, w1 * p.2 + w2 * q.2 + w3 * r.2) = r := by
      apply Prod.ext <;> grind
    rw [hpt]; exact hfr
  · have hw12_pos : 0 < w1 + w2 := by grind
    let α := w2 / (w1 + w2)
    have hα0 : 0 ≤ α := rat_div_nonneg hw2 hw12_pos
    have hα1 : α ≤ 1 := rat_div_le_of_mul_le hw12_pos (by grind)
    let m := segPt p q α
    have hm_le : f m ≤ M := by
      have hseg_pq : ∀ θ : Rat, 0 ≤ θ → θ ≤ 1 → S (segPt p q θ) := by
        intro θ h0 h1
        have hpt := htri (1 - θ) θ 0 (by grind) h0 (by grind) (by grind)
        have heq : segPt p q θ = ((1 - θ) * p.1 + θ * q.1 + 0 * r.1, (1 - θ) * p.2 + θ * q.2 + 0 * r.2) := by
          unfold segPt; apply Prod.ext <;> grind
        rw [heq]; exact hpt
      have h1 := convex_seg_le_of_bounded hf hb hseg_pq hα0 hα1
      have e1 := Rat.mul_nonneg (by grind : 0 ≤ 1 - α) (by grind : 0 ≤ M - f p)
      have e2 := Rat.mul_nonneg hα0 (by grind : 0 ≤ M - f q)
      have hcomb : (1 - α) * (M - f p) + α * (M - f q) = M - ((1 - α) * f p + α * f q) := by grind
      grind
    have hseg_mr : ∀ θ : Rat, 0 ≤ θ → θ ≤ 1 → S (segPt m r θ) := by
      intro θ h0 h1
      have hu1 := Rat.mul_nonneg (by grind : 0 ≤ 1 - θ) (by grind : 0 ≤ 1 - α)
      have hu2 := Rat.mul_nonneg (by grind : 0 ≤ 1 - θ) hα0
      have hpt := htri ((1 - θ) * (1 - α)) ((1 - θ) * α) θ hu1 hu2 h0 (by grind)
      have heq : segPt m r θ =
          ((1 - θ) * (1 - α) * p.1 + (1 - θ) * α * q.1 + θ * r.1,
           (1 - θ) * (1 - α) * p.2 + (1 - θ) * α * q.2 + θ * r.2) := by
        dsimp only [m]; unfold segPt; apply Prod.ext <;> grind
      rw [heq]; exact hpt
    have hfinal := convex_seg_le_of_bounded hf hb hseg_mr hw3 (by grind)
    have hpt_eq : segPt m r w3 =
        (w1 * p.1 + w2 * q.1 + w3 * r.1, w1 * p.2 + w2 * q.2 + w3 * r.2) := by
      have hw1eq : (1 - w3) * (1 - α) = w1 := by dsimp only [α]; grind
      have hw2eq : (1 - w3) * α = w2 := by dsimp only [α]; grind
      dsimp only [m]; unfold segPt
      apply Prod.ext
      · calc (1 - w3) * ((1 - α) * p.1 + α * q.1) + w3 * r.1
          _ = ((1 - w3) * (1 - α)) * p.1 + ((1 - w3) * α) * q.1 + w3 * r.1 := by grind
          _ = w1 * p.1 + w2 * q.1 + w3 * r.1 := by rw [hw1eq, hw2eq]
      · calc (1 - w3) * ((1 - α) * p.2 + α * q.2) + w3 * r.2
          _ = ((1 - w3) * (1 - α)) * p.2 + ((1 - w3) * α) * q.2 + w3 * r.2 := by grind
          _ = w1 * p.2 + w2 * q.2 + w3 * r.2 := by rw [hw1eq, hw2eq]
    rw [hpt_eq] at hfinal
    have e1 := Rat.mul_nonneg (by grind : 0 ≤ 1 - w3) (by grind : 0 ≤ M - f m)
    have e2 := Rat.mul_nonneg hw3 (by grind : 0 ≤ M - f r)
    have hcomb : (1 - w3) * (M - f m) + w3 * (M - f r) = M - ((1 - w3) * f m + w3 * f r) := by grind
    grind

/-! ### 3. Convexity of the Charts `L₀`, `L₁`, `H_gap` -/

private theorem conv3_ge {u1 u2 u3 a b c L : Rat}
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1 + u2 + u3 = 1)
    (ha : L ≤ a) (hb : L ≤ b) (hc : L ≤ c) :
    L ≤ u1 * a + u2 * b + u3 * c := by
  have e1 := Rat.mul_nonneg h1 (by grind : 0 ≤ a - L)
  have e2 := Rat.mul_nonneg h2 (by grind : 0 ≤ b - L)
  have e3 := Rat.mul_nonneg h3 (by grind : 0 ≤ c - L)
  have hcomb : u1 * (a - L) + u2 * (b - L) + u3 * (c - L) = (u1 * a + u2 * b + u3 * c) - L := by grind
  grind

private theorem conv3_lt {u1 u2 u3 a b c B : Rat}
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1 + u2 + u3 = 1)
    (ha : a < B) (hb : b < B) (hc : c < B) :
    u1 * a + u2 * b + u3 * c < B := by
  have e1 := Rat.mul_nonneg h1 (by grind : 0 ≤ B - a)
  have e2 := Rat.mul_nonneg h2 (by grind : 0 ≤ B - b)
  have e3 := Rat.mul_nonneg h3 (by grind : 0 ≤ B - c)
  have hpos : 0 < u1 * (B - a) + u2 * (B - b) + u3 * (B - c) := by
    by_cases hu1 : 0 < u1
    · have := Rat.mul_pos hu1 (by grind : 0 < B - a); grind
    · by_cases hu2 : 0 < u2
      · have := Rat.mul_pos hu2 (by grind : 0 < B - b); grind
      · have hu3 : 0 < u3 := by grind
        have := Rat.mul_pos hu3 (by grind : 0 < B - c); grind
  have hcomb : u1 * (B - a) + u2 * (B - b) + u3 * (B - c) = B - (u1 * a + u2 * b + u3 * c) := by grind
  grind

theorem InL0_convex {p q r : Pt} (hp : InL0 p) (hq : InL0 q) (hr : InL0 r)
    {u1 u2 u3 : Rat} (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1 + u2 + u3 = 1) :
    InL0 (u1 * p.1 + u2 * q.1 + u3 * r.1, u1 * p.2 + u2 * q.2 + u3 * r.2) := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩
  rcases hr with ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩
  refine ⟨conv3_ge h1 h2 h3 hs hp1 hq1 hr1,
          conv3_lt h1 h2 h3 hs hp2 hq2 hr2,
          conv3_ge h1 h2 h3 hs hp3 hq3 hr3,
          conv3_lt h1 h2 h3 hs hp4 hq4 hr4, ?_, ?_⟩
  · have hge := conv3_ge h1 h2 h3 hs (by grind : -(3 / 20) ≤ p.1 - p.2)
      (by grind : -(3 / 20) ≤ q.1 - q.2) (by grind : -(3 / 20) ≤ r.1 - r.2)
    have heq : u1 * (p.1 - p.2) + u2 * (q.1 - q.2) + u3 * (r.1 - r.2) =
        (u1 * p.1 + u2 * q.1 + u3 * r.1) - (u1 * p.2 + u2 * q.2 + u3 * r.2) := by grind
    grind
  · have hlt := conv3_lt h1 h2 h3 hs (by grind : p.1 - p.2 < 1 / 10)
      (by grind : q.1 - q.2 < 1 / 10) (by grind : r.1 - r.2 < 1 / 10)
    have heq : u1 * (p.1 - p.2) + u2 * (q.1 - q.2) + u3 * (r.1 - r.2) =
        (u1 * p.1 + u2 * q.1 + u3 * r.1) - (u1 * p.2 + u2 * q.2 + u3 * r.2) := by grind
    grind

theorem InH_gap_convex {g : Rat} {p q r : Pt}
    (hp : InH_gap g p) (hq : InH_gap g q) (hr : InH_gap g r)
    {u1 u2 u3 : Rat} (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (hs : u1 + u2 + u3 = 1) :
    InH_gap g (u1 * p.1 + u2 * q.1 + u3 * r.1, u1 * p.2 + u2 * q.2 + u3 * r.2) := by
  rcases hp with ⟨hp1, hp2, hp3, hp4, hp5⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4, hq5⟩
  rcases hr with ⟨hr1, hr2, hr3, hr4, hr5⟩
  refine ⟨conv3_ge h1 h2 h3 hs hp1 hq1 hr1,
          conv3_lt h1 h2 h3 hs hp2 hq2 hr2,
          conv3_ge h1 h2 h3 hs hp3 hq3 hr3, ?_,
          conv3_lt h1 h2 h3 hs hp5 hq5 hr5⟩
  have hge := conv3_ge h1 h2 h3 hs (by grind : -(2 / 5) ≤ p.1 - p.2)
    (by grind : -(2 / 5) ≤ q.1 - q.2) (by grind : -(2 / 5) ≤ r.1 - r.2)
  have heq : u1 * (p.1 - p.2) + u2 * (q.1 - q.2) + u3 * (r.1 - r.2) =
      (u1 * p.1 + u2 * q.1 + u3 * r.1) - (u1 * p.2 + u2 * q.2 + u3 * r.2) := by grind
  grind

/-! ### 4. Common Cyclic Comparisons, Low Bridge (`P_b`), and High Bridge (`Z`) -/

def hPt (a : Rat) : Pt := (a, 0)
def APt (a : Rat) : Pt := (a + 1 / 6, 1 / 3)
def ApPt (a : Rat) : Pt := (a + 5 / 12, 1 / 3)
def BPt (a : Rat) : Pt := (a + 1 / 3, 2 / 3)
def D1Pt (a : Rat) : Pt := (a + 1 / 12, 1 / 6)
def D2Pt (a : Rat) : Pt := (a + 5 / 24, 1 / 6)
def TPt (a b g : Rat) : Pt := (5 / 12 - 3 * a + 4 * b, 1 / 3 + 4 * g)
def WPt (a b g : Rat) : Pt := (1 / 2 - a + 2 * b, 1 / 4 + 2 * g)
def PPt (b g : Rat) : Pt := (b, 1 / 8 + g)
def xReflPt (a z τ : Rat) : Pt := (2 * z + 1 / 6 - a, 1 / 3 - 2 * τ)

/-- **Common Cyclic Comparisons (Theorem 1a):** For all `a ∈ [7/1000, 9/1000]`,
    `0 ≤ g ≤ 1/10000`, every potential on `S ⊇ L ∪ H_gap g` satisfies
    `f(A), f(B), f(A'), f(D_1), f(D_2) ≤ f(h)`. -/
theorem common_cyclic_comparisons {S : Pt → Prop} {f : Pt → Rat} {g : Rat}
    (hf : IsPotential S f)
    (hL : ∀ p, InL p → S p) (hH : ∀ p, InH_gap g p → S p)
    (_hg0 : 0 ≤ g) (hg1 : g ≤ 1 / 10000)
    {a : Rat} (ha0 : 7 / 1000 ≤ a) (ha1 : a ≤ 9 / 1000) :
    f (APt a) ≤ f (hPt a) ∧
    f (BPt a) ≤ f (hPt a) ∧
    f (ApPt a) ≤ f (hPt a) ∧
    f (D1Pt a) ≤ f (hPt a) ∧
    f (D2Pt a) ≤ f (hPt a) := by
  have hhS : S (hPt a) := hL _ (Or.inl (by unfold InL0 hPt; grind))
  have hhbS : S (barH (hPt a)) := hL _ (Or.inr (by unfold InL1 InL0 barH hPt; grind))
  have hAS : S (APt a) := hH _ (by unfold InH_gap APt; grind)
  have hApS : S (ApPt a) := hH _ (by unfold InH_gap ApPt; grind)
  have hBS : S (BPt a) := hH _ (by unfold InH_gap BPt; grind)
  have hD1S : S (D1Pt a) := hL _ (Or.inl (by unfold InL0 D1Pt; grind))
  have hD2S : S (D2Pt a) := hL _ (Or.inl (by unfold InL0 D2Pt; grind))
  have hbar_eq : f (barH (hPt a)) = f (hPt a) := half_period_eq_horiz hf hhS hhbS
  have h2A : 2 * f (APt a) ≤ f (hPt a) + f (BPt a) :=
    modMidpoint_le hf hhS hAS hBS ⟨0, 0, by unfold hPt APt BPt; grind, by unfold hPt APt BPt; grind⟩
  have h2B : 2 * f (BPt a) ≤ f (barH (hPt a)) + f (APt a) :=
    modMidpoint_le hf hhbS hBS hAS ⟨0, -1, by unfold barH hPt APt BPt; grind, by unfold barH hPt APt BPt; grind⟩
  rw [hbar_eq] at h2B
  have hAle : f (APt a) ≤ f (hPt a) := by grind
  have hBle : f (BPt a) ≤ f (hPt a) := by grind
  have h2Ap : 2 * f (ApPt a) ≤ f (barH (hPt a)) + f (BPt a) :=
    modMidpoint_le hf hhbS hApS hBS ⟨0, 0, by unfold barH hPt ApPt BPt; grind, by unfold barH hPt ApPt BPt; grind⟩
  rw [hbar_eq] at h2Ap
  have hAple : f (ApPt a) ≤ f (hPt a) := by grind
  have h2D1 : 2 * f (D1Pt a) ≤ f (hPt a) + f (APt a) :=
    modMidpoint_le hf hhS hD1S hAS ⟨0, 0, by unfold hPt D1Pt APt; grind, by unfold hPt D1Pt APt; grind⟩
  have h2D2 : 2 * f (D2Pt a) ≤ f (hPt a) + f (ApPt a) :=
    modMidpoint_le hf hhS hD2S hApS ⟨0, 0, by unfold hPt D2Pt ApPt; grind, by unfold hPt D2Pt ApPt; grind⟩
  exact ⟨hAle, hBle, hAple, by grind, by grind⟩

/-- **Common Low Bridge (`P_b`, Theorem 1b):** `f(P_b) ≤ f(h)`. -/
theorem common_low_bridge {S : Pt → Prop} {f : Pt → Rat} {lo hi g b : Rat}
    (hf : IsPotential S f) (hbnd : OscBounded S f lo hi)
    (hL : ∀ p, InL p → S p) (hH : ∀ p, InH_gap g p → S p)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1 / 10000)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 10000)
    {a : Rat} (ha0 : 7 / 1000 ≤ a) (ha1 : a ≤ 9 / 1000) :
    f (PPt b g) ≤ f (hPt a) := by
  have ⟨hA, hB, hAp, hD1, _⟩ := common_cyclic_comparisons hf hL hH hg0 hg1 ha0 ha1
  have hAH : InH_gap g (APt a) := by unfold InH_gap APt; grind
  have hApH : InH_gap g (ApPt a) := by unfold InH_gap ApPt; grind
  have hBH : InH_gap g (BPt a) := by unfold InH_gap BPt; grind
  let w1 := 16 * a - 16 * b - 4 * g
  let w2 := 1 - 16 * a + 16 * b - 8 * g
  let w3 := 12 * g
  have hT_eq : TPt a b g =
      (w1 * (APt a).1 + w2 * (ApPt a).1 + w3 * (BPt a).1,
       w1 * (APt a).2 + w2 * (ApPt a).2 + w3 * (BPt a).2) := by
    dsimp only [w1, w2, w3]; unfold TPt APt ApPt BPt
    apply Prod.ext <;> grind
  have hTle : f (TPt a b g) ≤ f (hPt a) := by
    rw [hT_eq]
    exact convex_tri_le_of_bounded hf hbnd
      (fun u1 u2 u3 h1 h2 h3 hs => hH _ (InH_gap_convex hAH hApH hBH h1 h2 h3 hs))
      hA hAp hB (by grind) (by grind) (by grind) (by grind)
  have hTS : S (TPt a b g) := by
    rw [hT_eq]
    exact hH _ (InH_gap_convex hAH hApH hBH (by grind) (by grind) (by grind) (by grind))
  have hD1S : S (D1Pt a) := hL _ (Or.inl (by unfold InL0 D1Pt; grind))
  have hD1bS : S (barH (D1Pt a)) := hL _ (Or.inr (by unfold InL1 InL0 barH D1Pt; grind))
  have hD1b_eq : f (barH (D1Pt a)) = f (D1Pt a) := half_period_eq_horiz hf hD1S hD1bS
  have hWS : S (WPt a b g) := hH _ (by unfold InH_gap WPt; grind)
  have h2W : 2 * f (WPt a b g) ≤ f (barH (D1Pt a)) + f (TPt a b g) :=
    modMidpoint_le hf hD1bS hWS hTS
      ⟨0, 0, by unfold barH D1Pt TPt WPt; grind, by unfold barH D1Pt TPt WPt; grind⟩
  have hWle : f (WPt a b g) ≤ f (hPt a) := by rw [hD1b_eq] at h2W; grind
  have hhS : S (hPt a) := hL _ (Or.inl (by unfold InL0 hPt; grind))
  have hhbS : S (barH (hPt a)) := hL _ (Or.inr (by unfold InL1 InL0 barH hPt; grind))
  have hhb_eq : f (barH (hPt a)) = f (hPt a) := half_period_eq_horiz hf hhS hhbS
  have hPS : S (PPt b g) := hL _ (Or.inl (by unfold InL0 PPt; grind))
  have h2P : 2 * f (PPt b g) ≤ f (barH (hPt a)) + f (WPt a b g) :=
    modMidpoint_le hf hhbS hPS hWS
      ⟨1, 0, by unfold barH hPt WPt PPt; grind, by unfold barH hPt WPt PPt; grind⟩
  rw [hhb_eq] at h2P
  grind

/-- **Common High Bridge (`Z`, Theorem 1c):** `f(Z) ≤ f(h)`. -/
theorem common_high_bridge {S : Pt → Prop} {f : Pt → Rat} {lo hi g a z τ : Rat}
    (hf : IsPotential S f) (hbnd : OscBounded S f lo hi)
    (hL : ∀ p, InL p → S p) (hH : ∀ p, InH_gap g p → S p)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1 / 10000)
    (ha0 : 7 / 1000 ≤ a) (ha1 : a ≤ 9 / 1000)
    (hZH : InH_gap g (z, 1 / 2 - τ))
    (hc2_nn : 0 ≤ 8 * (2 * z - 2 * a + τ))
    (hc1_nn : 0 ≤ (2 - 12 * τ) - 8 * (2 * z - 2 * a + τ))
    (hc0_nn : 0 ≤ 1 - (2 - 12 * τ)) :
    f (z, 1 / 2 - τ) ≤ f (hPt a) := by
  have ⟨_, hB, _, hD1, hD2⟩ := common_cyclic_comparisons hf hL hH hg0 hg1 ha0 ha1
  have hhL : InL0 (hPt a) := by unfold InL0 hPt; grind
  have hD1L : InL0 (D1Pt a) := by unfold InL0 D1Pt; grind
  have hD2L : InL0 (D2Pt a) := by unfold InL0 D2Pt; grind
  let c2 := 8 * (2 * z - 2 * a + τ)
  let c1 := (2 - 12 * τ) - c2
  let c0 := 1 - (2 - 12 * τ)
  have hx_eq : xReflPt a z τ =
      (c0 * (hPt a).1 + c1 * (D1Pt a).1 + c2 * (D2Pt a).1,
       c0 * (hPt a).2 + c1 * (D1Pt a).2 + c2 * (D2Pt a).2) := by
    dsimp only [c0, c1, c2]; unfold xReflPt hPt D1Pt D2Pt
    apply Prod.ext <;> grind
  have hxL0 : InL0 (xReflPt a z τ) := by
    rw [hx_eq]
    exact InL0_convex hhL hD1L hD2L hc0_nn hc1_nn hc2_nn (by dsimp only [c0, c1, c2]; grind)
  have hxS : S (xReflPt a z τ) := hL _ (Or.inl hxL0)
  have hxbS : S (barH (xReflPt a z τ)) := hL _ (Or.inr (by
    unfold InL1 barH; have : (xReflPt a z τ).1 + 1 / 2 - 1 / 2 = (xReflPt a z τ).1 := by grind
    rw [this]; exact hxL0))
  have hxle : f (xReflPt a z τ) ≤ f (hPt a) := by
    rw [hx_eq]
    exact convex_tri_le_of_bounded hf hbnd
      (fun u1 u2 u3 h1 h2 h3 hs => hL _ (Or.inl (InL0_convex hhL hD1L hD2L h1 h2 h3 hs)))
      (by grind) hD1 hD2 hc0_nn hc1_nn hc2_nn (by dsimp only [c0, c1, c2]; grind)
  have hxb_eq : f (barH (xReflPt a z τ)) = f (xReflPt a z τ) :=
    half_period_eq_horiz hf hxS hxbS
  have hBS : S (BPt a) := hH _ (by unfold InH_gap BPt; grind)
  have hZS : S (z, 1 / 2 - τ) := hH _ hZH
  have h2Z : 2 * f (z, 1 / 2 - τ) ≤ f (barH (xReflPt a z τ)) + f (BPt a) :=
    modMidpoint_le hf hxbS hZS hBS
      ⟨1, 0, by unfold barH xReflPt BPt; grind, by unfold barH xReflPt BPt; grind⟩
  rw [hxb_eq] at h2Z
  grind

/-! ### 5. Uniform-Gap & Reduced-Notch Exponential Blowup (`K ≥ (2^n - 1) / 36`) -/

/-- Exact stage step for the uniform gap and multiplicatively reduced notch family:
    `f(h_i) - m ≥ 2 * (f(h_{i+1}) - m) + 1/36`. -/
theorem uniform_stage_drop {S : Pt → Prop} {f : Pt → Rat} {lo hi g lam η m a : Rat}
    (hf : IsPotential S f) (hbnd : OscBounded S f lo hi)
    (hL : ∀ p, InL p → S p) (hH : ∀ p, InH_gap g p → S p)
    (hN : ∀ p, InN_scaled lam (9 / 100) p → S p)
    (hg0 : 0 ≤ g) (hlam1 : lam ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 10000) (hη_ge : g + (1 - lam) ≤ η)
    (ha0 : 7 / 1000 ≤ a) (ha_next : a + η ≤ 9 / 1000)
    (hm_Z : ∀ z τ : Rat, InH_gap g (z, 1 / 2 - τ) →
      (∀ α : Rat, 7 / 1000 ≤ α → α ≤ 9 / 1000 →
        0 ≤ 8 * (2 * z - 2 * α + τ) ∧
        0 ≤ (2 - 12 * τ) - 8 * (2 * z - 2 * α + τ) ∧
        0 ≤ 1 - (2 - 12 * τ)) →
      f (z, 1 / 2 - τ) ≤ m) :
    f (hPt a) - m ≥ 2 * (f (hPt (a + η)) - m) + 1 / 36 := by
  have hg1 : g ≤ 1 / 10000 := by grind
  have hlam0 : 9999 / 10000 ≤ lam := by grind
  let r := 1 / 8 + g
  have hr_lo : 1 / 8 ≤ r := by dsimp only [r]; grind
  have hr_hi : r ≤ 1251 / 10000 := by dsimp only [r]; grind
  have hr_pos : 0 < r := by grind
  let denom := 1 + a / r
  have hdenom_lo : 1 + (7 / 1000) / (1251 / 10000) ≤ denom := by
    dsimp only [denom]
    have hmul : ((7 / 1000 : Rat) / (1251 / 10000)) * r ≤ a := by
      have h1 : (7 / 1000 : Rat) / (1251 / 10000) = 70 / 1251 := by grind
      rw [h1]; grind
    have hle := rat_le_div_of_mul_le hr_pos hmul
    grind
  have hdenom_hi : denom ≤ 1072 / 1000 := by
    dsimp only [denom]
    have hle := rat_div_le_of_mul_le hr_pos (by grind : a ≤ (72 / 1000) * r)
    grind
  have hdenom_pos : 0 < denom := by grind
  let τ := (1 / 10 - a - 2 * η) / denom
  have hτ_lo : 1 / 12 < τ :=
    rat_lt_div_of_mul_lt hdenom_pos (by grind)
  have hτ_hi : τ < 9 / 100 :=
    rat_div_lt_of_mul_lt hdenom_pos (by grind)
  let ν := 1 - 8 * τ
  let ν' := 1 - τ / r
  have hν_lo : 28 / 100 < ν := by dsimp only [ν]; grind
  have hν_hi : ν < 1 / 3 := by dsimp only [ν]; grind
  have hdiff_eq : ν' - ν = (8 * g * τ) / r := by dsimp only [ν, ν', r]; grind
  have hdiff_nn : 0 ≤ ν' - ν := by
    rw [hdiff_eq]
    exact rat_div_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 8 * g) (by grind : 0 ≤ τ)) hr_pos
  have hdiff_hi : ν' - ν ≤ 576 / 100 * g := by
    rw [hdiff_eq]
    apply rat_div_le_of_mul_le hr_pos
    have h1 := Rat.mul_nonneg hg0 (by grind : 0 ≤ 576 / 100 * r - 8 * τ)
    have heq : g * (576 / 100 * r - 8 * τ) = (576 / 100 * g) * r - 8 * g * τ := by grind
    rw [heq] at h1; grind
  have hν'_hi : ν' < 1 := by
    have hpos : 0 < τ / r := rat_div_pos (by grind) hr_pos
    dsimp only [ν']; grind
  have hν'_lo : 28 / 100 < ν' := by grind
  have hτ_id : 1 / 10 - τ = (2 - ν') * a + 2 * η := by
    have h1 : τ * denom = 1 / 10 - a - 2 * η := by dsimp only [τ]; grind
    dsimp only [denom, ν'] at h1 ⊢
    grind
  -- Notch membership: `(1 + 8τ) * (lam * G τ - ν' * a) > 0`!
  have hnotch_num : 0 < (1 + 8 * τ) * (lam * G τ - ν' * a) := by
    have hident : (1 + 8 * τ) * (lam * G τ - ν' * a) =
        2 * lam * ν * η - a * (2 * (ν' - ν) + (1 - lam) * ν * (2 - ν')) := by
      have hG : (1 + 8 * τ) * G τ = (1 / 10 - τ) * ν := by
        have hne : 1 + 8 * τ ≠ 0 := by grind
        unfold G; dsimp only [ν]; grind
      have h1 : (1 + 8 * τ) * (lam * G τ - ν' * a) =
          lam * ((1 + 8 * τ) * G τ) - (1 + 8 * τ) * ν' * a := by grind
      have h8τ : 1 + 8 * τ = 2 - ν := by dsimp only [ν]; grind
      rw [h1, hG, hτ_id, h8τ]; grind
    rw [hident]
    have hlamν : 9999 / 10000 * (28 / 100) < lam * ν := by
      have e1 := Rat.mul_pos (by grind : 0 < lam) (by grind : 0 < ν - 28 / 100)
      have e2 := Rat.mul_nonneg (by grind : 0 ≤ lam - 9999 / 10000) (by grind : (0 : Rat) ≤ 28 / 100)
      have heq : lam * (ν - 28 / 100) + (lam - 9999 / 10000) * (28 / 100) =
          lam * ν - 9999 / 10000 * (28 / 100) := by grind
      grind
    have hterm1 := rat_mul_lt_mul_of_pos_right (by grind : 2 * (9999 / 10000 * (28 / 100)) < 2 * (lam * ν)) hη0
    have hterm1' : 2 * (9999 / 10000 * (28 / 100)) * η < 2 * lam * ν * η := by
      have : 2 * (lam * ν) * η = 2 * lam * ν * η := by grind
      rw [← this]; exact hterm1
    have hν2ν' : ν * (2 - ν') ≤ 2 := by
      have e1 := Rat.mul_nonneg (by grind : 0 ≤ 1 / 3 - ν) (by grind : 0 ≤ 2 - ν')
      have heq : (1 / 3 - ν) * (2 - ν') = (1 / 3) * (2 - ν') - ν * (2 - ν') := by grind
      rw [heq] at e1; grind
    have hp2 : (1 - lam) * ν * (2 - ν') ≤ 2 * (1 - lam) := by
      have e1 := Rat.mul_nonneg (by grind : 0 ≤ 1 - lam) (by grind : 0 ≤ 2 - ν * (2 - ν'))
      have heq : (1 - lam) * (2 - ν * (2 - ν')) = 2 * (1 - lam) - (1 - lam) * ν * (2 - ν') := by grind
      rw [heq] at e1; grind
    have hinner : 2 * (ν' - ν) + (1 - lam) * ν * (2 - ν') ≤ 12 * η := by grind
    have hterm2 : a * (2 * (ν' - ν) + (1 - lam) * ν * (2 - ν')) ≤ (9 / 1000) * (12 * η) := by
      have e1 := Rat.mul_nonneg (by grind : 0 ≤ a) (by grind : 0 ≤ 12 * η - (2 * (ν' - ν) + (1 - lam) * ν * (2 - ν')))
      have e2 := Rat.mul_nonneg (by grind : 0 ≤ 9 / 1000 - a) (by grind : 0 ≤ 12 * η)
      have heq : a * (12 * η - (2 * (ν' - ν) + (1 - lam) * ν * (2 - ν'))) + (9 / 1000 - a) * (12 * η) =
          (9 / 1000) * (12 * η) - a * (2 * (ν' - ν) + (1 - lam) * ν * (2 - ν')) := by grind
      grind
    grind
  have hν'a_lt : ν' * a < lam * G τ := by
    have h1 := rat_lt_of_mul_pos (by grind : 0 < 1 + 8 * τ)
      (by have : (lam * G τ - ν' * a) * (1 + 8 * τ) = (1 + 8 * τ) * (lam * G τ - ν' * a) := by grind
          rw [this]; exact hnotch_num)
    grind
  let X : Pt := (ν' * a, 1 / 2 + τ)
  let Y : Pt := (ν' * a, τ)
  let Z : Pt := (1 / 10 - τ, 1 / 2 - τ)
  have hν'a_nn : 0 ≤ ν' * a := Rat.mul_nonneg (by grind) (by grind)
  have hν'a_lt_a : ν' * a < a := by
    have h1 := Rat.mul_pos (by grind : 0 < 1 - ν') (by grind : 0 < a)
    have heq : (1 - ν') * a = a - ν' * a := by grind
    rw [heq] at h1; grind
  have hXS : S X := hN X (by
    unfold InN_scaled; dsimp only [X]
    have hsub : 1 / 2 + τ - 1 / 2 = τ := by grind
    rw [hsub]
    exact ⟨by grind, by grind, hν'a_nn, hν'a_lt⟩)
  have hYS : S Y := hL Y (Or.inl (by unfold InL0; dsimp only [Y]; grind))
  have hY_seg : Y = segPt (hPt a) (PPt 0 g) (1 - ν') := by
    unfold segPt hPt PPt; dsimp only [Y]
    apply Prod.ext
    · grind
    · dsimp only [ν', r]; grind
  have hseg_hP : ∀ θ : Rat, 0 ≤ θ → θ ≤ 1 → S (segPt (hPt a) (PPt 0 g) θ) := by
    intro θ h0 h1
    have hhL : InL0 (hPt a) := by unfold InL0 hPt; grind
    have hPL : InL0 (PPt 0 g) := by unfold InL0 PPt; grind
    have htri := InL0_convex hhL hPL hPL (by grind : 0 ≤ 1 - θ) h0 (by decide : (0 : Rat) ≤ 0) (by grind)
    have heq : segPt (hPt a) (PPt 0 g) θ =
        ((1 - θ) * (hPt a).1 + θ * (PPt 0 g).1 + 0 * (PPt 0 g).1,
         (1 - θ) * (hPt a).2 + θ * (PPt 0 g).2 + 0 * (PPt 0 g).2) := by
      unfold segPt; apply Prod.ext <;> grind
    rw [heq]; exact hL _ (Or.inl htri)
  have hYle_conv : f Y ≤ ν' * f (hPt a) + (1 - ν') * f (PPt 0 g) := by
    rw [hY_seg]
    have h1 := convex_seg_le_of_bounded hf hbnd hseg_hP (by grind : 0 ≤ 1 - ν') (by grind : 1 - ν' ≤ 1)
    have h2 : 1 - (1 - ν') = ν' := by grind
    rw [h2] at h1; exact h1
  have hP_le_h : f (PPt 0 g) ≤ f (hPt a) :=
    common_low_bridge hf hbnd hL hH hg0 hg1 (by grind) (by grind) ha0 (by grind)
  have hYle_h : f Y ≤ f (hPt a) := by
    have e1 := Rat.mul_nonneg (by grind : 0 ≤ 1 - ν') (by grind : 0 ≤ f (hPt a) - f (PPt 0 g))
    have heq : (1 - ν') * (f (hPt a) - f (PPt 0 g)) =
        f (hPt a) - (ν' * f (hPt a) + (1 - ν') * f (PPt 0 g)) := by grind
    grind
  have hX_eq_Y : f X = f Y := by
    have hbarV : X = barV Y := by unfold barV; dsimp only [X, Y]; apply Prod.ext <;> grind
    rw [hbarV]; exact half_period_eq_vert hf hYS (by rw [← hbarV]; exact hXS)
  have hXle : f X ≤ f (hPt a) := by rw [hX_eq_Y]; exact hYle_h
  have hZH : InH_gap g Z := by unfold InH_gap; dsimp only [Z]; grind
  have hZle : f Z ≤ m := by
    apply hm_Z (1 / 10 - τ) τ hZH
    intro α hα0 hα1
    exact ⟨by grind, by grind, by grind⟩
  have hZS : S Z := hH Z hZH
  have hhNextS : S (hPt (a + η)) := hL _ (Or.inl (by unfold InL0 hPt; grind))
  have hmid_eq : IsModMidpoint X (hPt (a + η)) Z := by
    refine ⟨0, 1, ?_, ?_⟩
    · dsimp only [X, Z]; unfold hPt; rw [hτ_id]; grind
    · dsimp only [X, Z]; unfold hPt; grind
  have hpot := hf X (hPt (a + η)) Z hXS hhNextS hZS hmid_eq
  have hdist : 1 / 36 < distSq X Z := by
    unfold distSq; dsimp only [X, Z]
    have hx2 := rat_sq_nonneg (ν' * a - (1 / 10 - τ))
    have hy2 : 1 / 36 < (2 * τ) * (2 * τ) := by
      have h1 := Rat.mul_pos (by grind : 0 < 2 * τ - 1 / 6) (by grind : 0 < 2 * τ + 1 / 6)
      have heq : (2 * τ - 1 / 6) * (2 * τ + 1 / 6) = (2 * τ) * (2 * τ) - 1 / 36 := by grind
      rw [heq] at h1; grind
    have hyeq : (1 / 2 + τ - (1 / 2 - τ)) = 2 * τ := by grind
    rw [hyeq]; grind
  grind

/-- Exact recurrence induction: if `x_i ≥ 2 x_{i+1} + c` for all `i < n` and `x_n ≥ 0`,
    then `x_0 ≥ (2^n - 1) * c`. -/
theorem recurrence_exp_blowup (n : Nat) (x : Nat → Rat) (c : Rat)
    (hstep : ∀ i < n, x i ≥ 2 * x (i + 1) + c) (hlast : 0 ≤ x n) :
    (twoPowRat n - 1) * c ≤ x 0 := by
  induction n generalizing x with
  | zero => simp only [twoPowRat]; grind
  | succ k ih =>
    have hrec := ih (fun i => x (i + 1)) (fun i hi => hstep (i + 1) (by omega)) hlast
    have h0 := hstep 0 (by omega)
    simp only [twoPowRat]
    grind

/-- Minimum of `f (hPt (a0 + j * η))` over `0 ≤ j ≤ n`. -/
def minAnchor (f : Pt → Rat) (a0 η : Rat) : Nat → Rat
  | 0 => f (hPt a0)
  | k + 1 =>
    let prev := minAnchor f a0 η k
    let cur := f (hPt (a0 + ((k + 1 : Nat) : Rat) * η))
    if cur ≤ prev then cur else prev

theorem minAnchor_le (f : Pt → Rat) (a0 η : Rat) (n : Nat) :
    ∀ j ≤ n, minAnchor f a0 η n ≤ f (hPt (a0 + (j : Rat) * η)) := by
  induction n with
  | zero =>
    intro j hj; have hj0 : j = 0 := by omega
    subst hj0
    have h0 : a0 + ((0 : Nat) : Rat) * η = a0 := by grind
    rw [h0]; simp only [minAnchor]; grind
  | succ k ih =>
    intro j hj
    simp only [minAnchor]
    by_cases hjk : j ≤ k
    · have hih := ih j hjk; split <;> grind
    · have hjeq : j = k + 1 := by omega
      subst hjeq; split <;> grind

theorem minAnchor_mem (f : Pt → Rat) (a0 η : Rat) (n : Nat) :
    ∃ j ≤ n, minAnchor f a0 η n = f (hPt (a0 + (j : Rat) * η)) := by
  induction n with
  | zero =>
    refine ⟨0, Nat.le_refl 0, ?_⟩
    have h0 : a0 + ((0 : Nat) : Rat) * η = a0 := by grind
    rw [h0]; rfl
  | succ k ih =>
    simp only [minAnchor]
    split
    · exact ⟨k + 1, Nat.le_refl _, rfl⟩
    · rcases ih with ⟨j, hj, hjeq⟩; exact ⟨j, by omega, hjeq⟩

/-- **Main Theorem 2 (Uniform-Gap & Reduced-Notch Exponential Blowup — ALL `0 < η ≤ 10⁻⁴`):**
    For EVERY `g ≥ 0`, `lam ≤ 1`, `0 < η ≤ 1/10000` with `g + (1 - lam) ≤ η`, and EVERY
    `n : Nat` with `(n : Rat) * η ≤ 1 / 500` (including `n = ⌊0.002 / η⌋`), every bounded
    midpoint potential on `InUniformFamily g lam` has oscillation
    `hi - lo ≥ (2^n - 1) / 36`. -/
theorem uniform_gap_exp_blowup {f : Pt → Rat} {lo hi g lam η : Rat} {n : Nat}
    (hf : IsPotential (InUniformFamily g lam) f)
    (hbnd : OscBounded (InUniformFamily g lam) f lo hi)
    (hg0 : 0 ≤ g) (hlam1 : lam ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 10000) (hη_ge : g + (1 - lam) ≤ η)
    (hn : (n : Rat) * η ≤ 1 / 500) :
    (twoPowRat n - 1) / 36 ≤ hi - lo := by
  have hg1 : g ≤ 1 / 10000 := by grind
  let a0 : Rat := 7 / 1000
  let m := minAnchor f a0 η n
  have hL : ∀ p, InL p → InUniformFamily g lam p := fun p hp => Or.inl hp
  have hH : ∀ p, InH_gap g p → InUniformFamily g lam p := fun p hp => Or.inr (Or.inl hp)
  have hN : ∀ p, InN_scaled lam (9 / 100) p → InUniformFamily g lam p := fun p hp => Or.inr (Or.inr hp)
  rcases minAnchor_mem f a0 η n with ⟨jMin, hjMin, hm_eq⟩
  have haj_lo : 7 / 1000 ≤ a0 + (jMin : Rat) * η := by
    have h1 := Rat.mul_nonneg (natCast_le_of_le (Nat.zero_le jMin)) (by grind : 0 ≤ η)
    dsimp only [a0]; grind
  have haj_hi : a0 + (jMin : Rat) * η ≤ 9 / 1000 := by
    have h1 := Rat.mul_le_mul_of_nonneg_right (natCast_le_of_le hjMin) (by grind : 0 ≤ η)
    dsimp only [a0]; grind
  have hm_Z : ∀ z τ : Rat, InH_gap g (z, 1 / 2 - τ) →
      (∀ α : Rat, 7 / 1000 ≤ α → α ≤ 9 / 1000 →
        0 ≤ 8 * (2 * z - 2 * α + τ) ∧
        0 ≤ (2 - 12 * τ) - 8 * (2 * z - 2 * α + τ) ∧
        0 ≤ 1 - (2 - 12 * τ)) →
      f (z, 1 / 2 - τ) ≤ m := by
    intro z τ hZH hw
    dsimp only [m]; rw [hm_eq]
    have ⟨hc2, hc1, hc0⟩ := hw (a0 + (jMin : Rat) * η) haj_lo haj_hi
    exact common_high_bridge hf hbnd hL hH hg0 hg1 haj_lo haj_hi hZH hc2 hc1 hc0
  have hstep : ∀ i < n,
      (f (hPt (a0 + (i : Rat) * η)) - m) ≥
      2 * (f (hPt (a0 + ((i + 1 : Nat) : Rat) * η)) - m) + 1 / 36 := by
    intro i hi
    have hi_lo : 7 / 1000 ≤ a0 + (i : Rat) * η := by
      have := Rat.mul_nonneg (natCast_le_of_le (Nat.zero_le i)) (by grind : 0 ≤ η)
      dsimp only [a0]; grind
    have hi_next : a0 + (i : Rat) * η + η ≤ 9 / 1000 := by
      have hcast : ((i + 1 : Nat) : Rat) = (i : Rat) + 1 := by grind
      have hle_in : ((i + 1 : Nat) : Rat) ≤ (n : Rat) := natCast_le_of_le (by omega)
      have h1 := Rat.mul_le_mul_of_nonneg_right hle_in (by grind : 0 ≤ η)
      rw [hcast] at h1
      dsimp only [a0]; grind
    have hdrop := uniform_stage_drop hf hbnd hL hH hN hg0 hlam1 hη0 hη1 hη_ge hi_lo hi_next hm_Z
    have heq : a0 + (i : Rat) * η + η = a0 + ((i + 1 : Nat) : Rat) * η := by
      have hcast : ((i + 1 : Nat) : Rat) = (i : Rat) + 1 := by grind
      grind
    rw [heq] at hdrop; exact hdrop
  have hlast : 0 ≤ f (hPt (a0 + (n : Rat) * η)) - m := by
    have := minAnchor_le f a0 η n n (Nat.le_refl n); grind
  have hblow := recurrence_exp_blowup n (fun i => f (hPt (a0 + (i : Rat) * η)) - m) (1 / 36) hstep hlast
  have h0_mem : InUniformFamily g lam (hPt (a0 + ((0 : Nat) : Rat) * η)) :=
    Or.inl (Or.inl (by unfold InL0 hPt; dsimp only [a0]; grind))
  have hm_mem : InUniformFamily g lam (hPt (a0 + (jMin : Rat) * η)) :=
    Or.inl (Or.inl (by unfold InL0 hPt; grind))
  have h0_hi := (hbnd _ h0_mem).2
  have hm_lo := (hbnd _ hm_mem).1
  rw [← hm_eq] at hm_lo
  grind

/-- **Main Theorem 3 (Full-Set Unboundedness on `R = L ∪ H ∪ N`):**
    No bounded midpoint potential exists on the full Definition 5.1 planar notch `R`. -/
theorem no_bounded_potential_on_R :
    ¬ ∃ (f : Pt → Rat) (lo hi : Rat), IsPotential InR f ∧ OscBounded InR f lo hi := by
  rintro ⟨f, lo, hi, hf, hbnd⟩
  have hsub : ∀ p, InUniformFamily 0 1 p → InR p := by
    intro p hp
    rcases hp with hL | hH | hN
    · exact Or.inl hL
    · exact Or.inr (Or.inl hH)
    · rcases hN with ⟨h1, h2, h3, h4⟩
      exact Or.inr (Or.inr ⟨h1, by grind, h3, by grind⟩)
  have hfU : IsPotential (InUniformFamily 0 1) f :=
    fun x y z hx hy hz hm => hf x y z (hsub x hx) (hsub y hy) (hsub z hz) hm
  have hbU : OscBounded (InUniformFamily 0 1) f lo hi :=
    fun p hp => hbnd p (hsub p hp)
  rcases exists_twoPowRat_mul_gt (ε := (1 : Rat)) (B := 36 * (hi - lo) + 1) (by grind) with ⟨k, hk⟩
  let n := k + 20
  let η : Rat := 1 / (500 * (n : Rat))
  have hn20 : (20 : Rat) ≤ (n : Rat) := natCast_le_of_le (by dsimp only [n]; omega)
  have h500n_pos : (0 : Rat) < 500 * (n : Rat) := by grind
  have hη0 : 0 < η := rat_div_pos (by grind) h500n_pos
  have hη1 : η ≤ 1 / 10000 :=
    rat_div_le_of_mul_le h500n_pos (by grind)
  have hn_prod : (n : Rat) * η ≤ 1 / 500 := by dsimp only [η]; grind
  have hblow := uniform_gap_exp_blowup hfU hbU (by grind) (by grind) hη0 hη1 (by grind) hn_prod
  have hmono : ∀ a b : Nat, a ≤ b → twoPowRat a ≤ twoPowRat b := by
    intro a b hab
    induction hab with
    | refl => grind
    | step => rename_i m' _ ih; simp only [twoPowRat]; have := twoPowRat_pos m'; grind
  have h2kn : twoPowRat k ≤ twoPowRat n := hmono k n (by omega)
  grind

end NotchGeometry
end NotchBlowup
