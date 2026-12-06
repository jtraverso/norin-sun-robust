module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset

namespace RobustNorinSun

variable {E : Type*} [DecidableEq E]

/-- Indicator of conflict between two marks. -/
def conflictAt (R : E → E → Bool) (x y : E) : ℕ := if R x y then 1 else 0

def degree (R : E → E → Bool) (s : Finset E) (x : E) : ℕ :=
  ∑ y ∈ s, conflictAt R x y

/-- Each unordered conflict is counted twice. -/
def orderedConflicts (R : E → E → Bool) (s : Finset E) : ℕ :=
  ∑ x ∈ s, degree R s x

theorem orderedConflicts_erase (R : E → E → Bool)
    (hsymm : ∀ x y, R x y = R y x) (hloop : ∀ x, R x x = false)
    {s : Finset E} {x : E} (hx : x ∈ s) :
    orderedConflicts R s = orderedConflicts R (s.erase x) + 2 * degree R s x := by
  have hself : conflictAt R x x = 0 := by simp [conflictAt, hloop]
  have hdegree (y : E) : degree R s y = degree R (s.erase x) y + conflictAt R y x := by
    exact (sum_erase_add _ (fun z => conflictAt R y z) hx).symm
  have hs : (∑ y ∈ s.erase x, conflictAt R y x) = degree R s x := by
    rw [hdegree x, hself, add_zero]
    apply sum_congr rfl
    intro y _
    simp only [conflictAt, hsymm y x]
  unfold orderedConflicts
  rw [← sum_erase_add _ _ hx]
  simp only [hdegree, sum_add_distrib]
  rw [hs]
  have hd := hdegree x
  rw [hself, add_zero] at hd
  omega

theorem orderedConflicts_even (R : E → E → Bool)
    (hsymm : ∀ x y, R x y = R y x) (hloop : ∀ x, R x x = false) (s : Finset E) :
    ∃ q : ℕ, orderedConflicts R s = 2*q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [orderedConflicts]⟩
  | @insert x s hx ih =>
    obtain ⟨q, hq⟩ := ih
    have h := orderedConflicts_erase R hsymm hloop (mem_insert_self x s)
    rw [erase_insert hx, hq] at h
    exact ⟨q + degree R (insert x s) x, by omega⟩

/-- Pruning at a real cutoff charges each deleted mark to disjoint conflicts. -/
theorem prune_conflicts (R : E → E → Bool)
    (hsymm : ∀ x y, R x y = R y x) (hloop : ∀ x, R x x = false)
    (a : ℝ) (s : Finset E) :
    ∃ u ⊆ s, (∀ x ∈ u, (degree R u x : ℝ) ≤ a) ∧
      2 * a * ((s.card : ℝ) - u.card) ≤ orderedConflicts R s := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hgood : ∀ x ∈ s, (degree R s x : ℝ) ≤ a
  · exact ⟨s, Subset.refl _, hgood, by simp⟩
  push Not at hgood
  obtain ⟨x, hx, hd⟩ := hgood
  obtain ⟨u, hu, hudegr, hucost⟩ := ih (s.erase x) (erase_ssubset hx)
  refine ⟨u, hu.trans (erase_subset _ _), hudegr, ?_⟩
  have hconf := orderedConflicts_erase R hsymm hloop hx
  have hc := card_erase_add_one hx
  have hconf' : (orderedConflicts R s : ℝ) =
        orderedConflicts R (s.erase x) + 2 * (degree R s x : ℝ) := by
      exact_mod_cast hconf
  have hc' : ((s.erase x).card : ℝ) + 1 = s.card := by exact_mod_cast hc
  nlinarith only [hconf', hc', hucost, hd, congrArg (fun k : ℝ => 2 * a * k) hc']

/-- With an integer cutoff every erasure pays for at least k+1 conflicts. -/
theorem prune_conflicts_integer (R : E → E → Bool)
    (hsymm : ∀ x y, R x y = R y x) (hloop : ∀ x, R x x = false)
    (k : ℕ) (s : Finset E) :
    ∃ u ⊆ s, (∀ x ∈ u, degree R u x ≤ k) ∧
      2 * (k+1) * (s.card-u.card) ≤ orderedConflicts R s := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hgood : ∀ x ∈ s, degree R s x ≤ k
  · exact ⟨s, Subset.refl _, hgood, by simp⟩
  push Not at hgood
  obtain ⟨x, hx, hd⟩ := hgood
  obtain ⟨u, hu, hdegr, hcost⟩ := ih (s.erase x) (erase_ssubset hx)
  refine ⟨u, hu.trans (erase_subset _ _), hdegr, ?_⟩
  have hc := card_erase_add_one hx
  have hcu := card_le_card hu
  have hdiff : s.card - u.card = (s.erase x).card - u.card + 1 := by omega
  have hcharge := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hd)
  rw [hdiff, Nat.mul_add, Nat.mul_one, orderedConflicts_erase R hsymm hloop hx]
  exact Nat.add_le_add hcost hcharge

/-- The hereditary linear bound implies the square-root bound for a fixed
ambient cost, with the conflict relation restricted to the current marks. -/
theorem square_root_of_linear (R : E → E → Bool)
    (hsymm : ∀ x y, R x y = R y x) (hloop : ∀ x, R x x = false)
    (A b B : ℝ) (hA : 0 < A) (s : Finset E)
    (linear : ∀ u ⊆ s, ∀ a : ℝ, 0 ≤ a →
      (∀ x ∈ u, (degree R u x : ℝ) ≤ a) → (u.card : ℝ) + b ≤ B + A * a) :
    (s.card : ℝ) + b ≤ B + 2 * Real.sqrt (A * ((orderedConflicts R s : ℝ) / 2)) := by
  let q : ℝ := (orderedConflicts R s : ℝ) / 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  by_cases hz : q = 0
  · have hz' : orderedConflicts R s = 0 := by
      have : (orderedConflicts R s : ℝ) = 0 := by dsimp [q] at hz; linarith
      exact_mod_cast this
    have hdeg (x : E) (hx : x ∈ s) : (degree R s x : ℝ) ≤ 0 := by
      have hp : degree R s x ≤ orderedConflicts R s :=
        Finset.single_le_sum (fun y (_ : y ∈ s) => Nat.zero_le (degree R s y)) hx
      rw [hz'] at hp
      exact_mod_cast hp
    simpa [q, hz'] using linear s (Subset.refl _) 0 (by norm_num) hdeg
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
    let a := Real.sqrt (q / A)
    have ha : 0 < a := Real.sqrt_pos.2 (div_pos hqpos hA)
    have ha2 : a ^ 2 = q / A := Real.sq_sqrt (by positivity)
    have haq : A * a ^ 2 = q := by rw [ha2, mul_div_cancel₀ _ hA.ne']
    obtain ⟨u, hu, hdeg, hcost⟩ := prune_conflicts R hsymm hloop a s
    have hreal : 2 * q = (orderedConflicts R s : ℝ) := by dsimp [q]; ring
    have hdiff : (s.card : ℝ) - u.card ≤ A * a := by
      apply le_of_mul_le_mul_left ?_ ha
      nlinarith only [hcost, haq, hreal]
    have hsqrt : Real.sqrt (A * q) = A * a := by
      rw [← haq, show A * (A * a ^ 2) = (A * a)^2 by ring,
        Real.sqrt_sq (mul_nonneg hA.le ha.le)]
    rw [show (orderedConflicts R s : ℝ) / 2 = q from rfl, hsqrt]
    have hbound := linear u hu a ha.le hdeg
    linarith only [hdiff, hbound]

#print axioms orderedConflicts_erase
#print axioms orderedConflicts_even
#print axioms prune_conflicts
#print axioms prune_conflicts_integer
#print axioms square_root_of_linear

end RobustNorinSun
