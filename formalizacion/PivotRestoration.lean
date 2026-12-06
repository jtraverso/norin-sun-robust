module

public import PivotIncidence
public import BlockCut
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

variable {V : Type*} [Fintype V]

def prescribedSide (c : V → V → ℕ) (u v x : V) : Option Bool :=
  if c u x = 2 then some false else if c v x = 2 then some true else none

def restorationTerm (c : V → V → ℕ) (s : V → Option Bool) (w x : V) : ℤ :=
  match s w, s x with
  | none, none => 0
  | some a, some b => 2 * edge c w x * (sameSide a b : ℤ) + 2 * mark c w x
  | _, _ => edge c w x + 2 * mark c w x

def freePair (s : V → Option Bool) (w x : V) : ℤ :=
  if s w = none ∧ s x = none then 1 else 0

theorem localExcess_symmetrized (c : V → V → ℕ)
    (hs : ∀ u v, c u v = c v u) (u v w x : V) :
    localExcess c u v w x + localExcess c u v x w =
      2 * (restorationTerm c (prescribedSide c u v) w x +
        freePair (prescribedSide c u v) w x - 1) := by
  have he : edge c x w = edge c w x := by unfold edge; rw [hs x w]
  have hm : mark c x w = mark c w x := by unfold mark; rw [hs x w]
  by_cases h₁ : c u w = 2 <;> by_cases h₂ : c v w = 2 <;>
    by_cases h₃ : c u x = 2 <;> by_cases h₄ : c v x = 2 <;>
    simp [localExcess, side, restorationTerm, prescribedSide, freePair,
      sameSide, h₁, h₂, h₃, h₄, he, hm] <;> ring

theorem pivot_restoration (c : V → V → ℕ)
    (hs : ∀ u v, c u v = c v u) (u v : V) :
    pivotExcess c u v =
      ∑ w, ∑ x, (restorationTerm c (prescribedSide c u v) w x +
        freePair (prescribedSide c u v) w x - 1) := by
  have hr := congrArg (fun f : V → V → ℤ => ∑ w, ∑ x, f w x)
    (funext fun w => funext fun x => localExcess_symmetrized c hs u v w x)
  simp only [sum_add_distrib, ← mul_sum] at hr
  rw [show (∑ w, ∑ x, localExcess c u v x w) =
    ∑ w, ∑ x, localExcess c u v w x from Finset.sum_comm] at hr
  unfold pivotExcess
  linarith only [hr]


def orderedCost (c : V → V → ℕ) (cut : V → Bool) (w x : V) : ℤ :=
  edge c w x * (sameSide (cut w) (cut x) : ℤ) + mark c w x

theorem restore_ordered_pair (c : V → V → ℕ) (s : V → Option Bool)
    (free : V → Bool) (w x : V) :
    orderedCost c (restoreCut s free false) w x +
      orderedCost c (restoreCut s free true) w x =
    2 * freePair s w x * orderedCost c free w x + restorationTerm c s w x := by
  unfold orderedCost
  have h : (sameSide (restoreCut s free false w) (restoreCut s free false x) : ℤ) +
      sameSide (restoreCut s free true w) (restoreCut s free true x) =
      twoOrientationCost s free w x := by
    exact_mod_cast restore_pair s free w x
  rw [show edge c w x * (sameSide (restoreCut s free false w) (restoreCut s free false x) : ℤ) +
        mark c w x +
      (edge c w x * (sameSide (restoreCut s free true w) (restoreCut s free true x) : ℤ) +
        mark c w x) =
      edge c w x * ((sameSide (restoreCut s free false w) (restoreCut s free false x) : ℤ) +
        sameSide (restoreCut s free true w) (restoreCut s free true x)) + 2 * mark c w x by ring, h]
  cases hw : s w <;> cases hx : s x <;>
    simp [hw, hx, freePair, restorationTerm, twoOrientationCost] <;> ring

theorem restore_ordered_cut (c : V → V → ℕ) (s : V → Option Bool) (free : V → Bool) :
    ∃ cut : V → Bool, 2 * (∑ w, ∑ x, orderedCost c cut w x) ≤
      2 * (∑ w, ∑ x, freePair s w x * orderedCost c free w x) +
        ∑ w, ∑ x, restorationTerm c s w x := by
  let total (f : Bool) := ∑ w, ∑ x, orderedCost c (restoreCut s free f) w x
  have he : total false + total true =
      2 * (∑ w, ∑ x, freePair s w x * orderedCost c free w x) +
        ∑ w, ∑ x, restorationTerm c s w x := by
    unfold total
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    apply sum_congr rfl
    intro x _
    simpa only [mul_assoc] using restore_ordered_pair c s free w x
  rcases le_total (total false) (total true) with h | h
  · exact ⟨restoreCut s free false, by change 2 * total false ≤ _; linarith only [h, he]⟩
  · exact ⟨restoreCut s free true, by change 2 * total true ≤ _; linarith only [h, he]⟩

#print axioms restore_ordered_cut

#print axioms pivot_restoration

end RobustNorinSun.FourPositions



