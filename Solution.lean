module

public import ThreeEqualAreas

/-!
# Solution: the numerical inequalities of the triangle and hexagon proofs

This module imports the proofs. It adds no declaration of its own: every declaration of
`Challenge.lean` is already in the imported modules under the same name.

* `Triangle3.tri3_caseA_core` and `Triangle3.tri3_box_core` are proved in
  `ThreeEqualAreas/Triangle3.lean`.
* The definitions `Hexagon3.g`, `Hexagon3.f2`, `Hexagon3.a` and the theorems
  `Hexagon3.mixed_case`, `Hexagon3.g_lt_width`, `Hexagon3.g_lt_f2`, `Hexagon3.f2_gt_width` and
  `Hexagon3.g2_gt_f2` are in `ThreeEqualAreas/Hexagon3.lean`, the definitions word for word as in
  `Challenge.lean`.

Comparator checks that each compared theorem here has the same statement as in
`Challenge.lean`, built on the same definitions, and that its proof uses only `propext`,
`Quot.sound` and `Classical.choice`.
-/
