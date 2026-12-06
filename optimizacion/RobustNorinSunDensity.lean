module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace RobustNorinSunDensity

noncomputable def cutConstant : ℝ := (13 + Real.sqrt 133) / 32

theorem high_degree_tail (d mu : ℝ) (hmu : 0 ≤ mu) (h : 2 * mu ≤ d) :
    d ^ 2 ≤ 4 * (d - mu) ^ 2 := by
  have hsum : 0 ≤ 3 * d - 2 * mu := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hsum]

theorem dense_open_wedge_budget (n m t D mu M V C : ℝ)
    (hmu : mu * n = 2 * m) (hV : V = D - 2 * mu * m)
    (hD : D ≤ (t + 2) * m + 4 * mu * M + 4 * V)
    (hbase : C * n * t + M / 2 + n / 4 ≤ m)
    (hmun : 0 ≤ mu) :
    (16 * C - 1) * t * m + 2 * m ≤ 3 * D := by
  have hscaled := mul_le_mul_of_nonneg_left hbase
    (show 0 ≤ 8 * mu by linarith)
  have hsub := congrArg (fun w : ℝ => 8 * C * t * w) hmu
  nlinarith only [hD, hV, hmu, hsub, hscaled]

theorem cut_constant_identity :
    (16 * cutConstant - 12) * (16 * cutConstant - 1) = 3 := by
  have hsq : Real.sqrt (133 : ℝ) ^ 2 = 133 := Real.sq_sqrt (by norm_num)
  unfold cutConstant
  nlinarith only [hsq]

theorem cut_constant_bounds : 3 / 4 ≤ cutConstant ∧ cutConstant < 767 / 1000 := by
  have hsq : Real.sqrt (133 : ℝ) ^ 2 = 133 := Real.sq_sqrt (by norm_num)
  have hnon := Real.sqrt_nonneg (133 : ℝ)
  unfold cutConstant
  constructor
  · by_contra! h
    have hbounded : Real.sqrt (133 : ℝ) ≤ 11 := by linarith
    nlinarith only [hsq, mul_nonneg hnon (sub_nonneg.mpr hbounded), hbounded]
  · by_contra! h
    have hbound : 1443 / 125 ≤ Real.sqrt (133 : ℝ) := by linarith
    have hs : 0 ≤ Real.sqrt (133 : ℝ) + 1443 / 125 := by linarith
    nlinarith only [hsq, mul_nonneg (sub_nonneg.mpr hbound) hs]

theorem pivot_after_open_wedges (t m D : ℝ) (ht : 0 ≤ t)
    (hbudget : (16 * cutConstant - 1) * t * m ≤ 3 * D) :
    (3 / 2) * t * D + t ^ 2 * m / 8 ≤ 2 * cutConstant * t * D := by
  have hpos : 0 < 16 * cutConstant - 1 := by
    have := cut_constant_bounds.1
    linarith
  apply le_of_mul_le_mul_left ?_ hpos
  have he := congrArg (fun w : ℝ => t * D * w) cut_constant_identity
  have hs := mul_le_mul_of_nonneg_left hbudget ht
  nlinarith only [hs, he]

#print axioms high_degree_tail
#print axioms dense_open_wedge_budget
#print axioms cut_constant_identity
#print axioms cut_constant_bounds
#print axioms pivot_after_open_wedges

end RobustNorinSunDensity
