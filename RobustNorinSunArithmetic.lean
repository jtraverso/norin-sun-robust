module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace RobustNorinSunArithmetic

/-- The numerator comparison needed to pay for a pivot from the improved global budget. -/
theorem dense_pivot_budget (n m q triples δ : ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ)
    (hdense : n * δ < m) (hm : 2 * m ≤ n ^ 2)
    (htri : 0 ≤ triples) (hcube : 2 * q + 3 * triples ≤ 8 * δ ^ 3) :
    n * q ≤ δ * (4 * (m ^ 2 / n) - 3 * triples) := by
  have hm0 : 0 ≤ m := (mul_nonneg hn.le hδ).trans hdense.le
  have hhalf : 2 * δ ≤ n := by
    by_contra! h
    have hp := mul_lt_mul_of_pos_left h hn
    nlinarith
  have hmoment : n * δ ^ 2 ≤ m ^ 2 / n := by
    apply (le_div_iff₀ hn).2
    have hp := mul_nonneg (sub_nonneg.mpr hdense.le)
      (add_nonneg hm0 (mul_nonneg hn.le hδ))
    nlinarith
  have hsum : n * q + 3 * δ * triples ≤ 4 * n * δ ^ 3 := by
    have hp := mul_le_mul_of_nonneg_left hcube hn.le
    have hr := mul_le_mul_of_nonneg_right hhalf htri
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hmoment (show 0 ≤ 4 * δ by positivity)
  nlinarith

theorem dense_pivot_budget_only_conflicts (n m q triples δ : ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ)
    (hdense : n * δ < m) (hm : 2 * m ≤ n ^ 2)
    (htri0 : 0 ≤ triples) (htri : 3 * triples ≤ q)
    (hcube : 3 * q ≤ 8 * δ ^ 3) :
    n * q ≤ δ * (4 * (m ^ 2 / n) - 3 * triples) := by
  exact dense_pivot_budget n m q triples δ hn hδ hdense hm htri0
    (by linarith)

/-- The hybrid pivot bound needs only the coarser union-neighborhood estimate. -/
theorem hybrid_pivot_budget (n m triples δ : ℝ)
    (hn : 0 < n) (hδ : 0 ≤ δ) (hdense : n * δ < m)
    (hcube : 3 * triples ≤ 4 * δ ^ 3) :
    3 * n * triples ≤ 4 * δ * (m ^ 2 / n) := by
  have hm0 : 0 ≤ m := (mul_nonneg hn.le hδ).trans hdense.le
  have hmoment : n * δ ^ 2 ≤ m ^ 2 / n := by
    apply (le_div_iff₀ hn).2
    have hp := mul_nonneg (sub_nonneg.mpr hdense.le)
      (add_nonneg hm0 (mul_nonneg hn.le hδ))
    nlinarith
  have hc := mul_le_mul_of_nonneg_left hcube hn.le
  have hp := mul_le_mul_of_nonneg_left hmoment (show 0 ≤ 4 * δ by positivity)
  nlinarith

theorem cubic_tangent (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    3 * a ^ 2 * x - x ^ 3 ≤ 2 * a ^ 3 := by
  have hh : 0 ≤ (x - a) ^ 2 * (x + 2 * a) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith

/-- With `16*x^3 = 27*u`, this is the exact capped-dual maximization. -/
theorem capped_dual_budget (n κ u x a : ℝ) (hκ : 0 ≤ κ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hx3 : 16 * x ^ 3 = 27 * u)
    (ha2 : 16 * κ * a ^ 2 = 3 * n) :
    n * x - 3 * κ * u ≤ 2 * n * a / 3 := by
  have hx' := congrArg (fun v : ℝ => κ * v) hx3
  have ha' := congrArg (fun v : ℝ => x * v) ha2
  have ha'' := congrArg (fun v : ℝ => a * v) ha2
  have hh := mul_le_mul_of_nonneg_left (cubic_tangent x a hx ha)
    (show 0 ≤ (16 : ℝ) * κ / 9 by positivity)
  nlinarith

theorem capped_dual_sqrt (n κ u x : ℝ) (hn : 0 ≤ n) (hκ : 0 < κ)
    (hx : 0 ≤ x) (hx3 : 16 * x ^ 3 = 27 * u) :
    n * x - 3 * κ * u ≤ 2 * n * Real.sqrt (3 * n / (16 * κ)) / 3 := by
  apply capped_dual_budget n κ u x _ hκ.le hx (Real.sqrt_nonneg _) hx3
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem old_to_improved_factor : Real.sqrt 3 / 6 < (2 : ℝ) / 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 3
  nlinarith

/-- Fully marked balanced complete tripartite graphs require `C ≥ 7/24`. -/
theorem tripartite_constant (s C : ℝ) (hs : 0 < s)
    (h : 3 * s ^ 2 + s ^ 2 ≤ (3 * s) ^ 2 / 4 + C * (3 * s) * (2 * s)) :
    7 / 24 ≤ C := by
  by_contra! hc
  have hp := mul_pos (sub_pos.mpr hc) (show 0 < s ^ 2 by positivity)
  nlinarith

theorem tripartite_upper (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbc : b ≤ c) :
    c * (a + b) + 2 * a * b ≤ (a + b + c) ^ 2 / 4 + (7 / 12) * (a + b + c) * c := by
  have hc : 0 ≤ c := ha.trans hac
  have hgap : 0 ≤ 2 * c - (a + b) := by linarith
  have hsum : 0 ≤ 3 * (a + b) + 5 * c := by positivity
  nlinarith [sq_nonneg (a - b), mul_nonneg hgap hsum]

theorem four_partite_upper (a b c d imbalance : ℝ) (hn : 0 ≤ a + b + c + d)
    (hab : a + b ≤ (a + b + c + d) / 2) (hd : imbalance ^ 2 ≤ d ^ 2) :
    (a + b + c + d) ^ 2 / 2 - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + imbalance ^ 2 / 4 ≤
      (7 / 12) * (a + b + c + d) * (c + d) := by
  have hmass : 3 * (a + b + c + d) ^ 2 ≤ 13 * (a ^ 2 + b ^ 2 + c ^ 2 + 3 * d ^ 2 / 4) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c),
      sq_nonneg (4 * a - 3 * d), sq_nonneg (4 * b - 3 * d), sq_nonneg (4 * c - 3 * d)]
  have h := mul_le_mul_of_nonneg_right hab hn
  nlinarith [sq_nonneg (a + b + c + d)]

theorem many_parts_upper (n k mass largest imbalance small : ℝ)
    (hn : 0 ≤ n) (hk : 5 ≤ k) (hmass : n ^ 2 ≤ k * mass)
    (hlarge : largest ^ 2 ≤ mass) (himb : imbalance ^ 2 ≤ largest ^ 2)
    (hsmall : k * small ≤ 2 * n) :
    n ^ 2 / 2 - mass + imbalance ^ 2 / 4 ≤ (7 / 12) * n * (n - small) := by
  have hk0 : 0 < k := by linarith
  apply le_of_mul_le_mul_left ?_ hk0
  have h := mul_le_mul_of_nonneg_left (himb.trans hlarge) hk0.le
  have hs := mul_le_mul_of_nonneg_right hsmall hn
  have hkn := mul_le_mul_of_nonneg_right hk (sq_nonneg n)
  nlinarith

/-- Normalized budget for arbitrary marks in a balanced complete tripartite graph. -/
theorem balanced_tripartite_arbitrary_marks (x z : ℝ)
    (hz0 : 0 ≤ z) (hz2 : z ≤ 2) (hfirst : (2 - z) * x ≤ 2)
    (hsecond : (4 - z) * x ≤ 6) : x ≤ 5 / 4 + 7 * z / 8 := by
  by_contra! h
  by_cases hz : z ≤ 1
  · have hmul := mul_pos (show 0 < 2 - z by linarith) (sub_pos.mpr h)
    have hs := mul_nonneg hz0 (show 0 ≤ 1 - z by linarith)
    nlinarith
  · have hmul := mul_pos (show 0 < 4 - z by linarith) (sub_pos.mpr h)
    have hs := mul_nonneg (show 0 ≤ 2 - z by linarith) (show 0 ≤ 7 * z - 4 by linarith)
    nlinarith

/-- Each neighbor of a fully marked triangle pays at most three quarters per conflict. -/
theorem marked_triangle_neighbor (j h : ℕ) (hj : j ≤ 3) (hh : h ≤ j) :
    2 * j + 4 * h ≤ 6 + 3 * h * (j - 1) := by
  interval_cases j <;> interval_cases h <;> decide

theorem marked_triangle_restoration (n t : ℝ) (ht : 2 ≤ t) :
    (n - 3) ^ 2 / 4 + (3 / 2) * (n - 3) * t +
      4 + (3 / 2) * (n - 3) + (9 / 4) * (t - 2) ≤ n ^ 2 / 4 + (3 / 2) * n * t := by
  nlinarith

theorem linear_pivot_budget (pivot_sum weighted degree_square block_sum t : ℝ)
    (hpivot : pivot_sum ≤ weighted) (hweighted : weighted ≤ 3 * t * degree_square)
    (hblock : block_sum = 2 * degree_square) : pivot_sum ≤ (3 / 2) * t * block_sum := by
  rw [hblock]
  nlinarith

theorem linear_capped_dual_budget (n κ u : ℝ) (hn : 0 ≤ n) (hκ : 0 < κ)
    (hu : 0 ≤ u) : Real.sqrt (27 * n * u) - 3 * κ * u ≤ 9 * n / (4 * κ) := by
  have hs : Real.sqrt (27 * n * u) ^ 2 = 27 * n * u := Real.sq_sqrt (by positivity)
  by_cases hz : u = 0
  · simp only [hz, mul_zero, Real.sqrt_zero, sub_zero]
    positivity
  · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
    apply (le_div_iff₀ (show 0 < 4 * κ by positivity)).2
    by_contra! hh
    have hp := mul_pos (show 0 < 3 * u by positivity) (sub_pos.mpr hh)
    nlinarith [sq_nonneg (Real.sqrt (27 * n * u) - 6 * κ * u)]

theorem refined_pivot_edge_budget (a b delta degreeSum t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ delta)
    (hs : 2 * a + delta ≤ degreeSum) (ht : a + b ≤ t) :
    (3 / 2) * (a + b) * degreeSum + ((a - b) * delta - delta ^ 2) / 2 ≤
      (4 - Real.sqrt 6) * t * degreeSum := by
  let q : ℝ := Real.sqrt 6
  let eta : ℝ := 5 - 2 * q
  change _ ≤ (4 - q) * t * degreeSum
  have hq : q ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hqBound : q ≤ 5 / 2 := by nlinarith [sq_nonneg (q - 5 / 2)]
  have heta : 0 ≤ eta := by dsimp [eta]; linarith
  have hdegree : 0 ≤ degreeSum := (by positivity : 0 ≤ 2 * a + delta).trans hs
  have hlocal : (a - b) * delta - delta ^ 2 ≤ eta * a * (2 * a + delta) := by
    have ha2 := congrArg (fun z : ℝ => z * a ^ 2) hq
    dsimp [eta]
    nlinarith [sq_nonneg (delta - (q - 2) * a), mul_nonneg hb hd]
  have hcapacity := mul_le_mul_of_nonneg_left hs (mul_nonneg heta ha)
  have hbalance := mul_nonneg heta (mul_nonneg hb hdegree)
  have hglobal := mul_le_mul_of_nonneg_right ht
    (mul_nonneg (show 0 ≤ 4 - q by linarith) hdegree)
  dsimp [eta] at hlocal hcapacity hbalance
  nlinarith

theorem refined_triangle_restoration (t : ℝ) (ht : 0 ≤ t) :
    (9 / 4) * t - 11 / 4 ≤ 3 * ((4 - Real.sqrt 6) / 2) * t := by
  have hq : Real.sqrt (6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hqBound : Real.sqrt (6 : ℝ) ≤ 5 / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (6 : ℝ) - 5 / 2)]
  nlinarith [mul_le_mul_of_nonneg_right hqBound ht]

theorem conflict_imbalance_budget (a b delta t : ℝ) (hd : 0 ≤ delta) (hab : a - b ≤ t) :
    ((a - b) * delta - delta ^ 2) / 2 ≤ t ^ 2 / 8 := by
  nlinarith [mul_le_mul_of_nonneg_right hab hd, sq_nonneg (delta - t / 2)]

theorem refined_dense_budget (n m t D : ℝ) (hn : 0 < n) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hdense : ((3 + Real.sqrt 10) / 8) * n * t ≤ m) (hdegree : 4 * m ^ 2 ≤ n * D) :
    (3 / 2) * t * D + t ^ 2 * m / 8 ≤ 2 * ((3 + Real.sqrt 10) / 8) * t * D := by
  let q : ℝ := Real.sqrt 10
  let C : ℝ := (3 + q) / 8
  change C * n * t ≤ m at hdense
  change _ ≤ 2 * C * t * D
  have hq : q ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hC : 0 < C := by dsimp [C, q]; positivity
  have hD : 4 * C * t * m ≤ D := by
    apply le_of_mul_le_mul_left ?_ hn
    nlinarith [mul_le_mul_of_nonneg_right hdense (show 0 ≤ 4 * m by positivity)]
  have hidentity : 64 * C ^ 2 - 48 * C = 1 := by dsimp [C]; nlinarith
  have hscaled := congrArg (fun z : ℝ => z * t * D) hidentity
  apply le_of_mul_le_mul_left ?_ (show 0 < 32 * C by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hD ht]

theorem refined_dense_triangle_restoration (t : ℝ) (ht : 0 ≤ t) :
    (9 / 4) * t - 11 / 4 ≤ 3 * ((3 + Real.sqrt 10) / 8) * t := by
  have hq : Real.sqrt (10 : ℝ) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hqBound : 3 ≤ Real.sqrt (10 : ℝ) := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < 3 + Real.sqrt (10 : ℝ) by positivity)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hqBound ht]

theorem refined_capped_dual_budget (C n κ u : ℝ) (hC : 0 ≤ C) (hn : 0 ≤ n)
    (hκ : 0 < κ) (hu : 0 ≤ u) :
    Real.sqrt (18 * C * n * u) - 3 * κ * u ≤ 3 * C * n / (2 * κ) := by
  have hs : Real.sqrt (18 * C * n * u) ^ 2 = 18 * C * n * u := Real.sq_sqrt (by positivity)
  by_cases hz : u = 0
  · simp only [hz, mul_zero, Real.sqrt_zero, sub_zero]
    positivity
  · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
    apply (le_div_iff₀ (show 0 < 2 * κ by positivity)).2
    by_contra! hh
    have hp := mul_pos (show 0 < 6 * u by positivity) (sub_pos.mpr hh)
    nlinarith [sq_nonneg (Real.sqrt (18 * C * n * u) - 6 * κ * u)]

end RobustNorinSunArithmetic

#print axioms RobustNorinSunArithmetic.dense_pivot_budget
#print axioms RobustNorinSunArithmetic.dense_pivot_budget_only_conflicts
#print axioms RobustNorinSunArithmetic.hybrid_pivot_budget
#print axioms RobustNorinSunArithmetic.capped_dual_sqrt
#print axioms RobustNorinSunArithmetic.tripartite_constant
#print axioms RobustNorinSunArithmetic.tripartite_upper
#print axioms RobustNorinSunArithmetic.four_partite_upper
#print axioms RobustNorinSunArithmetic.many_parts_upper
#print axioms RobustNorinSunArithmetic.balanced_tripartite_arbitrary_marks
#print axioms RobustNorinSunArithmetic.marked_triangle_neighbor
#print axioms RobustNorinSunArithmetic.marked_triangle_restoration
#print axioms RobustNorinSunArithmetic.linear_pivot_budget
#print axioms RobustNorinSunArithmetic.linear_capped_dual_budget
#print axioms RobustNorinSunArithmetic.refined_pivot_edge_budget
#print axioms RobustNorinSunArithmetic.refined_triangle_restoration
#print axioms RobustNorinSunArithmetic.refined_capped_dual_budget
#print axioms RobustNorinSunArithmetic.conflict_imbalance_budget
#print axioms RobustNorinSunArithmetic.refined_dense_budget
#print axioms RobustNorinSunArithmetic.refined_dense_triangle_restoration
