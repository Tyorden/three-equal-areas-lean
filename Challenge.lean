module

public import Mathlib

@[expose] public section

/-!
Statements only (proofs are `sorry`), copied from `ThreeEqualAreas/Triangle3.lean` and
`ThreeEqualAreas/Hexagon3.lean`, the Lean files of the Zenodo record
https://doi.org/10.5281/zenodo.25140718 (version 3: https://doi.org/10.5281/zenodo.25179650).

They are the numerical inequalities used in the preprint T. S. Orden, "Least-perimeter partitions
of the equilateral triangle and of the regular hexagon into three regions of equal area"
(computer-assisted, not peer reviewed). Lean checks these inequalities only. The geometric steps
of the proofs of the two theorems of the preprint are not formalized.

Triangle (Section 4 of the preprint, version 3):
* `Triangle3.tri3_caseA_core`: pi (6 sqrt 3 + 4 sqrt 6) > 54, the squared form of Lemma 4.4.
* `Triangle3.tri3_box_core`: the inequality behind the worst corner (1/4, 7/20, 2/5) of the area
  box of Proposition 4.6, in squared form.

Hexagon (Section 5 of the preprint, version 3), side 1, a = sqrt 3 / 2 (one third of the area):
the five inequalities (N1) g(a) < f2(a) < g(2a), (N2) g(a) < sqrt 3 < f2(a) and
(N3) 2 g(a) + f2(a) > 3 sqrt 3 of Lemma 5.13.
-/

namespace Triangle3

theorem tri3_caseA_core : Real.pi * (6 * Real.sqrt 3 + 4 * Real.sqrt 6) > 54 := by
  sorry

theorem tri3_box_core :
    Real.pi * Real.sqrt 3 * (1 / 2 + Real.sqrt (7 / 20) + Real.sqrt (3 / 5)) ^ 2 > 18 := by
  sorry

end Triangle3

namespace Hexagon3

/-- Wedge bound (60 degrees, corner triangle of area sqrt 3 / 4 filled). -/
noncomputable def g (x : ℝ) : ℝ := Real.sqrt (2 * Real.pi / 3 * (x + Real.sqrt 3 / 4))

/-- Cone bound (120 degrees). -/
noncomputable def f2 (x : ℝ) : ℝ := Real.sqrt (4 * Real.pi * x / 3)

/-- One third of the area of the regular hexagon of side 1. -/
noncomputable def a : ℝ := Real.sqrt 3 / 2

/-- The binding inequality (mixed case): two caps and one corner region cost more than the candidate. -/
theorem mixed_case : 3 * Real.sqrt 3 < 2 * g a + f2 a := by
  sorry

/-- The cap bound is below the width sqrt 3 (so fbar a = g a). -/
theorem g_lt_width : g a < Real.sqrt 3 := by
  sorry

/-- The cap bound is below the corner bound (so f a = g a). -/
theorem g_lt_f2 : g a < f2 a := by
  sorry

/-- The corner bound exceeds the width sqrt 3 (case of two pieces joining the same opposite sides). -/
theorem f2_gt_width : Real.sqrt 3 < f2 a := by
  sorry

/-- g (2a) exceeds f2 a (so the confinement case follows from the mixed case). -/
theorem g2_gt_f2 : f2 a < g (2 * a) := by
  sorry

end Hexagon3
