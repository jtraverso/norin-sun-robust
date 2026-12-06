module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset

namespace RobustNorinSun

variable {V : Type*}

/-- The prescribed vertices keep their sides. The free cut can be flipped. -/
def restoreCut (side : V → Option Bool) (free : V → Bool) (flip : Bool) (x : V) : Bool :=
  (side x).getD (if flip then !(free x) else free x)

def sameSide (x y : Bool) : ℕ := if x = y then 1 else 0

def twoOrientationCost (side : V → Option Bool) (free : V → Bool) (x y : V) : ℕ :=
  match side x, side y with
  | none, none => 2 * sameSide (free x) (free y)
  | some a, some b => 2 * sameSide a b
  | _, _ => 1

theorem restore_pair (side : V → Option Bool) (free : V → Bool) (x y : V) :
    sameSide (restoreCut side free false x) (restoreCut side free false y) +
      sameSide (restoreCut side free true x) (restoreCut side free true y) =
    twoOrientationCost side free x y := by
  rcases hx : side x with _ | a <;> rcases hy : side y with _ | b <;>
    cases hfx : free x <;> cases hfy : free y <;>
    simp [sameSide, restoreCut, twoOrientationCost, hx, hy, hfx, hfy]
  all_goals first
    | cases a <;> cases b <;> decide
    | cases a <;> decide
    | cases b <;> decide

/-- For arbitrary ordered-pair weights, at least one orientation has twice
its cost bounded by the two-orientation accounting. -/
theorem restore_cut_average [Fintype V] (weight : V → V → ℝ)
    (side : V → Option Bool) (free : V → Bool) :
    ∃ flip : Bool,
      2 * (∑ x, ∑ y, weight x y *
        (sameSide (restoreCut side free flip x) (restoreCut side free flip y) : ℝ)) ≤
      ∑ x, ∑ y, weight x y * (twoOrientationCost side free x y : ℝ) := by
  classical
  let f (b : Bool) := ∑ x, ∑ y, weight x y *
    (sameSide (restoreCut side free b x) (restoreCut side free b y) : ℝ)
  have he : f false + f true =
      ∑ x, ∑ y, weight x y * (twoOrientationCost side free x y : ℝ) := by
    dsimp only [f]
    simp only [← sum_add_distrib, ← mul_add]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    congr 1
    exact_mod_cast restore_pair side free x y
  rcases le_total (f false) (f true) with h | h
  · exact ⟨false, by change 2 * f false ≤ _; linarith only [he, h]⟩
  · exact ⟨true, by change 2 * f true ≤ _; linarith only [he, h]⟩

#print axioms restore_pair
#print axioms restore_cut_average

end RobustNorinSun
