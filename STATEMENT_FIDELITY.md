# Statement Fidelity Audit — `NotchBlowup`

This audit confirms that every Lean 4 theorem statement in `NotchBlowup` and `lean/Challenge.lean` faithfully encodes the intended mathematical statement in `paper/main.tex` without vacuous hypotheses, division-by-zero junk values, or hidden axioms.

- `IsPotential S f` encodes `f x + f z >= 2 * f y + distSq x z` whenever `IsModMidpoint x y z` (`exists m1 m2 : Int, x.1 + z.1 = 2*y.1 + m1 /\ x.2 + z.2 = 2*y.2 + m2`), while `IsStrictPotential S f` explicitly adds `x != z`.
- `natCeil_spec` verifies exact integer ceiling inequalities `(natCeil q : Rat) - 1 < q <= (natCeil q : Rat)` over `Rat` with zero division-by-zero edge cases.
- `grid_footprints_disjoint` proves pairwise disjointness for ALL distinct integer lattice vectors `(i1, i2) != (j1, j2)` and ALL `eta > 0`.

## Palomar Challenge / Solution Target Alignment
All targets declared with `sorry` in `lean/Challenge.lean` are discharged cleanly in `lean/Solution.lean` with `-DwarningAsError=true` and zero `sorry`:
- `Challenge.planar_notch_uniform_and_full_obstruction`
- `Challenge.binary_grid_and_strict_endpoint_dichotomy`
