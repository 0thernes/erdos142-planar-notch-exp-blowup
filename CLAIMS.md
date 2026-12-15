# Claims Ledger — `NotchBlowup`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #18 and #37 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Exact planar notch uniform stage-doubling drop f(h_i) - m >= 2(f(h_{i+1}) - m) + 1/36, exponential blowup K >= (2^n - 1)/36 for all 0 < eta <= 10^-4, and full-set impossibility on R | Lean 4.35.0 kernel (`NotchGeometry.uniform_stage_drop`, `uniform_gap_exp_blowup`, `no_bounded_potential_on_R`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C2 | All-scale (L_0 >= 14) exact rounding bounds with uniform notch margin G(tau) - u > (23/100)*eta, finite binary-tree reconstruction on rho*Z^2, Lipschitz bound G(tau) - G(tau+q) <= (26/10)q, disjoint D*Z^2 translation triangles of area 2^{-2L_0}/(2*1024^2), and closing blowup K >= (2^{2^{L_0-10}} - 1)/36 | Lean 4.35.0 kernel (`BinaryGridAndEscape.arbitrary_scale_rounding_bounds`..`two_anchor_closing_blowup`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C3 | Strict distinct-endpoint (x != z) continuity survival: horizontal continuity alone recovers IsPotential and full-set unboundedness on R, while without continuity an explicit 2-point discrete counterexample breaks f(h) = f(barH h) | Lean 4.35.0 kernel (`BinaryGridAndEscape.strict_potential_to_full_of_horizCont`, `strict_continuous_no_bounded_potential_on_R`, `discrete_strict_potential_breaks_half_period`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C4 | Independent exact Fraction verification of all rounding margins and concrete site counts at L_0 = 14 (281 sites, min margin 0.289725*eta) and L_0 = 15 (604 sites, min margin 0.286423*eta) | Independent Python `fractions.Fraction` oracle (`scripts/verify_notch_blowup_oracle.py`) | Computationally cross-checked (100% match) |
