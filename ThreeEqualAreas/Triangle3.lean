/-
Numerical inequalities used in the triangle part of the paper (Dec 12, 2026; no native_decide).
tri3_caseA_core : pi (6 sqrt 3 + 4 sqrt 6) > 54, the squared form of Lemma 4.4 of the paper.
tri3_box_core   : the inequality behind the worst corner (1/4, 7/20, 2/5) of the area box of
                  Proposition 4.6 of the paper, in squared form.
The geometric steps of the proof are not formalized.
-/
module

public import Mathlib

@[expose] public section

namespace Triangle3

theorem tri3_caseA_core : Real.pi * (6 * Real.sqrt 3 + 4 * Real.sqrt 6) > 54 := by
  have h3 : (1.7:ℝ) < Real.sqrt 3 := by
    have h : Real.sqrt ((1.7:ℝ) ^ 2) < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h6 : (2.4:ℝ) < Real.sqrt 6 := by
    have h : Real.sqrt ((2.4:ℝ) ^ 2) < Real.sqrt 6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hs : (19.8:ℝ) < 6 * Real.sqrt 3 + 4 * Real.sqrt 6 := by linarith
  have hpi := Real.pi_gt_three
  have := mul_lt_mul hpi (le_of_lt hs) (by norm_num) (le_of_lt Real.pi_pos)
  linarith

theorem tri3_box_core :
    Real.pi * Real.sqrt 3 * (1 / 2 + Real.sqrt (7 / 20) + Real.sqrt (3 / 5)) ^ 2 > 18 := by
  have h3 : (1.732:ℝ) < Real.sqrt 3 := by
    have h : Real.sqrt ((1.732:ℝ) ^ 2) < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h35 : (0.5916:ℝ) < Real.sqrt (7 / 20) := by
    have h : Real.sqrt ((0.5916:ℝ) ^ 2) < Real.sqrt (7 / 20) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have h60 : (0.7745:ℝ) < Real.sqrt (3 / 5) := by
    have h : Real.sqrt ((0.7745:ℝ) ^ 2) < Real.sqrt (3 / 5) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hpi : (3.1415:ℝ) < Real.pi := Real.pi_gt_d4
  have hs : (1.8661:ℝ) < 1 / 2 + Real.sqrt (7 / 20) + Real.sqrt (3 / 5) := by linarith
  have hsq : (1.8661:ℝ) ^ 2 < (1 / 2 + Real.sqrt (7 / 20) + Real.sqrt (3 / 5)) ^ 2 :=
    pow_lt_pow_left₀ hs (by norm_num) (by norm_num)
  have hp3 : (3.1415:ℝ) * 1.732 < Real.pi * Real.sqrt 3 :=
    mul_lt_mul hpi (le_of_lt h3) (by norm_num) (le_of_lt Real.pi_pos)
  have := mul_lt_mul hp3 (le_of_lt hsq) (by norm_num) (by positivity)
  norm_num at this ⊢
  linarith

end Triangle3

#print axioms Triangle3.tri3_caseA_core
#print axioms Triangle3.tri3_box_core
