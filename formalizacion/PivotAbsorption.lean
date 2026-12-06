module

public import WedgeAndPrice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

variable {V : Type*} [Fintype V]

theorem absorption_scalar (a b d e t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hde : 0 ≤ d + e) (hab : a + b ≤ t) :
    2 * (a * (d + 2*e) + b * (e + 2*d)) - (d-e)^2 ≤
      3*t*(d+e) + t^2/4 := by
  have ht : 0 ≤ t := by linarith
  have hsq : (a-b)^2 ≤ t^2 := by
    have hp : 0 ≤ t + (a-b) := by linarith
    have hm : 0 ≤ t - (a-b) := by linarith
    nlinarith only [mul_nonneg hp hm]
  nlinarith only [hsq, sq_nonneg (e-d-(a-b)/2),
    mul_nonneg (sub_nonneg.mpr hab) hde]

theorem absorption (s a : V → V → ℝ) (d : V → ℝ) (t : ℝ)
    (hs : ∀ u v, s u v = s v u) (hs0 : ∀ u v, 0 ≤ s u v)
    (ha : ∀ u v, 0 ≤ a u v) (hd : ∀ v, 0 ≤ d v)
    (hc : ∀ u v, s u v ≠ 0 → a u v + a v u ≤ t) :
    (∑ u, ∑ v, s u v * (4*a u v*(d u + 2*d v) - (d u-d v)^2)) ≤
      ∑ u, ∑ v, s u v * (3*t*(d u+d v) + t^2/4) := by
  classical
  let F (u v : V) := s u v * (4*a u v*(d u + 2*d v) - (d u-d v)^2)
  have hswap : (∑ u, ∑ v, F v u) = ∑ u, ∑ v, F u v := Finset.sum_comm
  have hpoint (u v : V) :
      (1/2) * (F u v + F v u) ≤ s u v * (3*t*(d u+d v) + t^2/4) := by
    unfold F
    rw [← hs u v]
    by_cases hz : s u v = 0
    · simp [hz]
    · have h := mul_le_mul_of_nonneg_left
        (absorption_scalar (a u v) (a v u) (d u) (d v) t
          (ha u v) (ha v u) (add_nonneg (hd u) (hd v)) (hc u v hz)) (hs0 u v)
      convert h using 1 <;> ring
  have hh := sum_le_sum (fun u (_ : u ∈ (univ : Finset V)) =>
    sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hpoint u v))
  simp only [← mul_sum, Finset.sum_add_distrib, hswap] at hh
  change (∑ u, ∑ v, F u v) ≤ _
  linarith only [hh]

#print axioms absorption

end RobustNorinSun.FourPositions




