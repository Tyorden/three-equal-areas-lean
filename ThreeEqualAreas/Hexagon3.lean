/-
Numerical inequalities used in the hexagon part of the paper (Dec 12, 2026; no native_decide).
For side 1 and three equal areas a = sqrt 3 / 2:
g x = sqrt((2 pi / 3)(x + sqrt 3 / 4)) is the bound from the 60 degree cone with the corner triangle added,
f2 x = sqrt(4 pi x / 3) is the bound from the 120 degree cone.
The five theorems below are the inequalities (N1), (N2), (N3) of Lemma 5.13 of the paper.
The geometric steps of the proof are not formalized.
-/
module

public import Mathlib

@[expose] public section

namespace Hexagon3

/-- Wedge bound (60 degrees, corner triangle of area sqrt 3 / 4 filled). -/
noncomputable def g (x : ℝ) : ℝ := Real.sqrt (2 * Real.pi / 3 * (x + Real.sqrt 3 / 4))

/-- Cone bound (120 degrees). -/
noncomputable def f2 (x : ℝ) : ℝ := Real.sqrt (4 * Real.pi * x / 3)

/-- One third of the area of the regular hexagon of side 1. -/
noncomputable def a : ℝ := Real.sqrt 3 / 2

theorem s3_lo : (1.732 : ℝ) < Real.sqrt 3 := by
  rw [show (1.732 : ℝ) = Real.sqrt (1.732 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem s3_hi : Real.sqrt 3 < (1.7321 : ℝ) := by
  rw [show (1.7321 : ℝ) = Real.sqrt (1.7321 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem s3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The binding inequality (mixed case): two caps and one corner region cost more than the candidate. -/
theorem mixed_case : 3 * Real.sqrt 3 < 2 * g a + f2 a := by
  unfold g f2 a
  have hp := Real.pi_gt_d2
  have h3l := s3_lo
  have h3h := s3_hi
  have hprod := mul_pos (sub_pos.2 hp) (sub_pos.2 h3l)
  have h1 : (1.649 : ℝ) < Real.sqrt (2 * Real.pi / 3 * (Real.sqrt 3 / 2 + Real.sqrt 3 / 4)) := by
    rw [show (1.649 : ℝ) = Real.sqrt (1.649 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_lt_sqrt (by norm_num)
    nlinarith
  have h2 : (1.904 : ℝ) < Real.sqrt (4 * Real.pi * (Real.sqrt 3 / 2) / 3) := by
    rw [show (1.904 : ℝ) = Real.sqrt (1.904 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_lt_sqrt (by norm_num)
    nlinarith
  linarith

/-- The cap bound is below the width sqrt 3 (so fbar a = g a). -/
theorem g_lt_width : g a < Real.sqrt 3 := by
  unfold g a
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h3l := s3_lo
  have h3h := s3_hi
  have hprod := mul_pos (sub_pos.2 hp) (sub_pos.2 h3h)
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith

/-- The cap bound is below the corner bound (so f a = g a). -/
theorem g_lt_f2 : g a < f2 a := by
  unfold g f2 a
  have hp0 := Real.pi_pos
  have h3l := s3_lo
  have hprod := mul_pos hp0 (lt_trans (by norm_num) h3l : (0 : ℝ) < Real.sqrt 3)
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith

/-- The corner bound exceeds the width sqrt 3 (case of two pieces joining the same opposite sides). -/
theorem f2_gt_width : Real.sqrt 3 < f2 a := by
  unfold f2 a
  have hp := Real.pi_gt_d2
  have h3l := s3_lo
  have h3h := s3_hi
  have hprod := mul_pos (sub_pos.2 hp) (sub_pos.2 h3l)
  have h : (1.8 : ℝ) < Real.sqrt (4 * Real.pi * (Real.sqrt 3 / 2) / 3) := by
    rw [show (1.8 : ℝ) = Real.sqrt (1.8 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_lt_sqrt (by norm_num)
    nlinarith
  linarith

/-- g (2a) exceeds f2 a (so the confinement case follows from the mixed case). -/
theorem g2_gt_f2 : f2 a < g (2 * a) := by
  unfold g f2 a
  have hp0 := Real.pi_pos
  have h3l := s3_lo
  have hprod := mul_pos hp0 (lt_trans (by norm_num) h3l : (0 : ℝ) < Real.sqrt 3)
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith

end Hexagon3

#print axioms Hexagon3.mixed_case
#print axioms Hexagon3.g_lt_width
#print axioms Hexagon3.g_lt_f2
#print axioms Hexagon3.f2_gt_width
#print axioms Hexagon3.g2_gt_f2
