module

public import PivotAbsorption
public import PivotRestoration
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pivot_block_card (c : V → V → Fin 3)
    (ht : ∀ u v w, c u v = 2 → c u w = 2 → c v w ≠ 2)
    {u v : V} (huv : c u v = 2) :
    ((univ.filter (fun w => prescribedSide (colorVal c) u v w ≠ none)).card : ℤ) =
      markedDegreeInt (colorVal c) u + markedDegreeInt (colorVal c) v := by
  classical
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    markedDegreeInt, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  have cv (x y : V) : colorVal c x y = 2 ↔ c x y = 2 :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  by_cases h₁ : c u w = 2
  · have h₂ := ht u v w huv h₁
    simp [prescribedSide, mark, cv, h₁, h₂]
  · by_cases h₂ : c v w = 2 <;> simp [prescribedSide, mark, cv, h₁, h₂]

theorem pivot_from_budget (c : V → V → Fin 3)
    (hs : ∀ u v, c u v = c v u) (hd : ∀ u, c u u = 0)
    (ht : ∀ u v w, c u v = 2 → c u w = 2 → c v w ≠ 2)
    (t C : ℝ) (hm : ∃ u v, c u v = 2)
    (hconf : ∀ u v, c u v = 2 →
      (wedgeDegree (colorVal c) u v : ℝ) + wedgeDegree (colorVal c) v u ≤ t)
    (hbudget :
      let a := colorVal c
      (∑ u, ∑ v, (mark a u v : ℝ) *
        (3*t*((markedDegreeInt a u : ℝ)+markedDegreeInt a v) + t^2/4)) ≤
      4*C*t*(∑ u, ∑ v, (mark a u v : ℝ) *
        ((markedDegreeInt a u : ℝ)+markedDegreeInt a v))) :
    ∃ u v, c u v = 2 ∧
      (pivotExcess (colorVal c) u v : ℝ) ≤
        4*C*t*((univ.filter (fun w => prescribedSide (colorVal c) u v w ≠ none)).card : ℝ) := by
  classical
  let z := colorVal c
  let s (u v : V) : ℝ := mark z u v
  let a (u v : V) : ℝ := wedgeDegree z u v
  let d (u : V) : ℝ := markedDegreeInt z u
  let F (u v : V) : ℝ := pivotExcess z u v
  have tag (u v : V) : z u v = 2 ↔ c u v = 2 :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have s_form (u v : V) : s u v = if c u v = 2 then 1 else 0 := by
    simp [s, mark, tag]
  have mark_nonneg (u v : V) : 0 ≤ mark z u v := by unfold mark; split <;> decide
  have edge_nonneg (u v : V) : 0 ≤ edge z u v := by unfold edge; split <;> decide
  have hp := absorption s a d t
    (fun u v => by simp [s_form, hs u v])
    (fun u v => by rw [s_form]; split <;> norm_num)
    (fun u v => by
      change (0 : ℝ) ≤ (wedgeDegree z u v : ℝ)
      exact_mod_cast (show 0 ≤ wedgeDegree z u v from
        sum_nonneg fun w _ => mul_nonneg (mark_nonneg u w) (edge_nonneg v w)))
    (fun u => by
      change (0 : ℝ) ≤ (markedDegreeInt z u : ℝ)
      exact_mod_cast (show 0 ≤ markedDegreeInt z u from sum_nonneg fun v _ => mark_nonneg u v))
    (fun u v h => hconf u v (by by_contra h'; simp [s_form, h'] at h))
  have hh : (∑ u, ∑ v, s u v * (F u v + (d u - d v)^2)) ≤
      4 * ∑ u, ∑ v, s u v * a u v * (d u + 2*d v) := by
    dsimp only [s, a, d, F, z]
    exact_mod_cast certified_pivot_excess c hs hd ht
  have hmain : (∑ u, ∑ v, s u v * F u v) ≤
      ∑ u, ∑ v, s u v * (4*C*t*(d u+d v)) := by
    change (∑ u, ∑ v, s u v * (3*t*(d u+d v) + t^2/4)) ≤
      4*C*t*(∑ u, ∑ v, s u v * (d u+d v)) at hbudget
    have hhleft : (∑ u, ∑ v, s u v * (F u v + (d u - d v)^2)) =
        (∑ u, ∑ v, s u v * F u v) + (∑ u, ∑ v, s u v * (d u - d v)^2) := by
      simp only [mul_add, sum_add_distrib]
    rw [hhleft] at hh
    have he : (∑ u, ∑ v, s u v * (4*a u v*(d u+2*d v)-(d u-d v)^2)) =
        4*(∑ u, ∑ v, s u v*a u v*(d u+2*d v)) -
        (∑ u, ∑ v, s u v*(d u-d v)^2) := by
      simp only [mul_sub, sum_sub_distrib, mul_sum]
      congr 1
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring
    rw [he] at hp
    have hc : (∑ u, ∑ v, s u v * (4*C*t*(d u+d v))) =
        4*C*t*(∑ u, ∑ v, s u v * (d u+d v)) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring
    rw [hc]
    linarith only [hh, hp, hbudget]
  by_contra! H
  have hlt (u v : V) : s u v * (4*C*t*(d u+d v)) ≤ s u v * F u v := by
    rw [s_form]
    split
    next h =>
      simp only [one_mul]
      have hcard := pivot_block_card c ht h
      have hcard' : ((univ.filter (fun w => prescribedSide z u v w ≠ none)).card : ℝ) =
          d u + d v := by dsimp only [d, z]; exact_mod_cast hcard
      exact le_of_lt (hcard' ▸ H u v h)
    next => simp
  obtain ⟨u, v, huv⟩ := hm
  have hcard := pivot_block_card c ht huv
  have hcard' : ((univ.filter (fun w => prescribedSide z u v w ≠ none)).card : ℝ) =
      d u + d v := by dsimp only [d, z]; exact_mod_cast hcard
  have hstrict : s u v * (4*C*t*(d u+d v)) < s u v * F u v := by
    rw [s_form, if_pos huv, one_mul, one_mul, ← hcard']
    exact H u v huv
  have hinner := sum_lt_sum (fun w (_ : w ∈ (univ : Finset V)) => hlt u w)
    ⟨v, mem_univ _, hstrict⟩
  have houter := sum_lt_sum (fun x (_ : x ∈ (univ : Finset V)) =>
    sum_le_sum (fun y _ => hlt x y)) ⟨u, mem_univ _, hinner⟩
  exact (not_lt_of_ge hmain) houter

#print axioms pivot_from_budget

end RobustNorinSun.FourPositions


