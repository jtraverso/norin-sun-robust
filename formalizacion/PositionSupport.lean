module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset

namespace RobustNorinSun

abbrev Positions (V : Type*) := V × V × V × V

def positionSupport {V : Type*} [DecidableEq V] (p : Positions V) : Finset V :=
  {p.1, p.2.1, p.2.2.1, p.2.2.2}

theorem positionSupport_card {V : Type*} [DecidableEq V] (p : Positions V) :
    (positionSupport p).card ≤ 4 := by
  unfold positionSupport
  have h₁ := Finset.card_insert_le p.1 {p.2.1, p.2.2.1, p.2.2.2}
  have h₂ := Finset.card_insert_le p.2.1 {p.2.2.1, p.2.2.2}
  have h₃ := Finset.card_insert_le p.2.2.1 {p.2.2.2}
  rw [card_singleton] at h₃
  omega

/-- The proof by a table on the distinct vertices in a quadruple is valid
even when some positions coincide. -/
theorem position_sum_le_of_fibers {V : Type*} [Fintype V] [DecidableEq V]
    (left right : Positions V → ℤ)
    (localBound : ∀ S : Finset V, S.card ≤ 4 →
      (∑ p ∈ (univ : Finset (Positions V)).filter (fun p => positionSupport p = S), left p) ≤
      ∑ p ∈ (univ : Finset (Positions V)).filter (fun p => positionSupport p = S), right p) :
    (∑ p, left p) ≤ ∑ p, right p := by
  classical
  let supports := (univ : Finset (Positions V)).image positionSupport
  have mem (p : Positions V) (_ : p ∈ (univ : Finset (Positions V))) :
      positionSupport p ∈ supports := mem_image_of_mem _ (mem_univ p)
  rw [← sum_fiberwise_of_maps_to mem left, ← sum_fiberwise_of_maps_to mem right]
  apply sum_le_sum
  intro S hS
  obtain ⟨p, _, rfl⟩ := mem_image.mp hS
  exact localBound _ (positionSupport_card p)

#print axioms positionSupport_card
#print axioms position_sum_le_of_fibers

end RobustNorinSun
