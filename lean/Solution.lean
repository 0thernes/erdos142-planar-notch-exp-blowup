import NotchBlowup

namespace Challenge

open NotchBlowup.NotchGeometry
open NotchBlowup.BinaryGridAndEscape

theorem planar_notch_uniform_and_full_obstruction :
    (∀ (f : Pt → Rat) (lo hi g lam η : Rat) (n : Nat),
      IsPotential (InUniformFamily g lam) f →
      OscBounded (InUniformFamily g lam) f lo hi →
      0 ≤ g → lam ≤ 1 → 0 < η → η ≤ 1 / 10000 → g + (1 - lam) ≤ η →
      (n : Rat) * η ≤ 1 / 500 →
      (twoPowRat n - 1) / 36 ≤ hi - lo) ∧
    (¬ ∃ (f : Pt → Rat) (lo hi : Rat), IsPotential InR f ∧ OscBounded InR f lo hi) :=
  ⟨fun _ _ _ _ _ _ _ hf hb hg hlam hη0 hη1 hge hn =>
     uniform_gap_exp_blowup hf hb hg hlam hη0 hη1 hge hn,
   no_bounded_potential_on_R⟩

theorem binary_grid_and_strict_endpoint_dichotomy :
    (∀ (η : Rat), 0 < η → ∀ (i1 i2 j1 j2 : Int), (i1, i2) ≠ (j1, j2) →
      ∀ (u1 u2 : Pt), InTransTri η u1 → InTransTri η u2 →
      let D := η / 384
      ((i1 : Rat) * D + u1.1, (i2 : Rat) * D + u1.2) ≠
      ((j1 : Rat) * D + u2.1, (j2 : Rat) * D + u2.2)) ∧
    (¬ ∃ (f : Pt → Rat) (lo hi : Rat),
      IsStrictPotential InR f ∧ (∀ p, InR p → HorizContAt InR f p) ∧ OscBounded InR f lo hi) ∧
    (let h0 : Pt := (1 / 128, 0)
     let S : Pt → Prop := fun p => p = h0 ∨ p = barH h0
     let f : Pt → Rat := fun p => if p = h0 then 0 else 1
     IsStrictPotential S f ∧ OscBounded S f 0 1 ∧ f h0 ≠ f (barH h0)) :=
  ⟨fun _ hη _ _ _ _ hne _ _ hu1 hu2 => grid_footprints_disjoint hη hne hu1 hu2,
   strict_continuous_no_bounded_potential_on_R,
   discrete_strict_potential_breaks_half_period⟩

end Challenge
