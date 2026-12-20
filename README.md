# Midpoint inequalities on a planar notch and binary grids

[Release evidence and replication](RELEASE_EVIDENCE.md) · [Library reports](NotchBlowup/VerifyAxioms.lean) · [Comparator solution](lean/Solution.lean)

**Scope of the current review.** The uniform separation condition and the distinct-endpoint condition must be distinguished. Finite-grid inequalities require the stated scales and domain. The older study below includes historical terminology. The exact theorem statements determine the proof scope. This edition makes no claim of priority or independent peer review.

## Original study


**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-planar-notch-exp-blowup](https://github.com/0thernes/erdos142-planar-notch-exp-blowup)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #18 and #37 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true NotchBlowup/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh NotchBlowup
```

Verbatim `#print axioms` output (`NotchBlowup/VerifyAxioms.lean`):
```text
'NotchBlowup.NotchGeometry.half_period_eq_horiz' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.NotchGeometry.half_period_eq_vert' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.NotchGeometry.convex_seg_le_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.NotchGeometry.convex_tri_le_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.NotchGeometry.common_cyclic_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.NotchGeometry.common_low_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.NotchGeometry.common_high_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.NotchGeometry.uniform_stage_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.NotchGeometry.uniform_gap_exp_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.NotchGeometry.no_bounded_potential_on_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.BinaryGridAndEscape.arbitrary_scale_rounding_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NotchBlowup.BinaryGridAndEscape.yNode_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.BinaryGridAndEscape.binary_tree_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.BinaryGridAndEscape.binary_tree_on_rho_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.BinaryGridAndEscape.binary_tree_finite_potential_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NotchBlowup.BinaryGridAndEscape.notch_G_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.BinaryGridAndEscape.translated_notch_survives' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.BinaryGridAndEscape.grid_footprints_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.BinaryGridAndEscape.transTri_area_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.BinaryGridAndEscape.two_anchor_closing_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]
'NotchBlowup.BinaryGridAndEscape.strict_potential_half_period_eq_horiz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NotchBlowup.BinaryGridAndEscape.strict_potential_half_period_eq_vert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NotchBlowup.BinaryGridAndEscape.strict_potential_to_full_of_horizCont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NotchBlowup.BinaryGridAndEscape.strict_continuous_no_bounded_potential_on_R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NotchBlowup.BinaryGridAndEscape.discrete_strict_potential_breaks_half_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `NotchBlowup.lean` and `NotchBlowup/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_planar_notch_exp_blowup.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
