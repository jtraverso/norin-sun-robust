module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace RobustNorinSunOptimization

theorem dual_integer_interpolation (A F p q rho j : ℝ)
    (hl : 0 ≤ (j + 1) * rho - 1) (hr : 0 ≤ 1 - j * rho)
    (h₁ : j * F ≤ p * A * j * (j - 1) + q)
    (h₂ : (j + 1) * F ≤ p * A * (j + 1) * j + q) :
    F - rho * q ≤ p * A * (2 * j - rho * j * (j + 1)) := by
  have hL := mul_le_mul_of_nonneg_left h₁ hl
  have hR := mul_le_mul_of_nonneg_left h₂ hr
  nlinarith only [hL, hR]

theorem normalized_gap (rho j : ℝ) :
    rho * (1 - rho / 4) ≤ 1 - 2 * rho * j + rho ^ 2 * j * (j + 1) := by
  nlinarith only [sq_nonneg (1 - rho * j - rho / 2)]

theorem imbalance_at_unit_degree (a b d : ℝ) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) (hd : d = 0 ∨ 1 ≤ d) :
    (a - b) * d - d ^ 2 ≤ 0 := by
  rcases hd with h | h
  · rw [h]
    nlinarith
  · have hbound : 0 ≤ d - (a - b) := by linarith
    have hd0 : 0 ≤ d := by linarith
    nlinarith only [mul_nonneg hbound hd0]

theorem flag_obstruction (h k : ℝ) (h₀ : -4 + 4 * h ≤ 0)
    (h₁ : 12 - 4 * h ≤ k) : 8 ≤ k := by
  linarith

theorem cut_budget_from_rounding (b base error W r eps e : ℝ)
    (heps : 0 ≤ eps) (hcut : b ≤ base + 3 * W + error)
    (hround : (1 - eps) * W - eps * (e - 3 * W) - 1 ≤ r) :
    (1 + 2 * eps) * (b - base - error) ≤ 3 * (r + eps * e + 1) := by
  have hscale : 0 ≤ 1 + 2 * eps := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hcut hscale
  nlinarith only [hscaled, hround]

#print axioms dual_integer_interpolation
#print axioms normalized_gap
#print axioms imbalance_at_unit_degree
#print axioms flag_obstruction
#print axioms cut_budget_from_rounding

end RobustNorinSunOptimization
