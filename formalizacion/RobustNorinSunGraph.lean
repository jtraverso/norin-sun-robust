module

public import RobustNorinSunLinear
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

open Finset

namespace RobustNorinSun

open FourPositions

variable {V : Type*} [Fintype V]

/-- The internal edges of a two-coloring, considered as a spanning graph. -/
def internalGraph (G : SimpleGraph V) (cut : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ cut x = cut y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

def conflictsAt (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (u v : V) : ℕ :=
  ((univ : Finset V).filter (fun w => S.Adj u w ∧ G.Adj v w)).card +
    ((univ : Finset V).filter (fun w => S.Adj v w ∧ G.Adj u w)).card

private theorem ordered_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u, ∑ v, if G.Adj u v then (1 : ℝ) else 0) = 2*(Nat.card G.edgeSet : ℝ) := by
  have h : (∑ u, ∑ v, if G.Adj u v then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
    rw [G.two_mul_card_edgeFinset]
    calc
      _ = ∑ p : V × V, if G.Adj p.1 p.2 then (1 : ℕ) else 0 :=
        (Fintype.sum_prod_type (fun p : V × V => if G.Adj p.1 p.2 then (1 : ℕ) else 0)).symm
      _ = _ := sum_boole (R := ℕ) (fun (x,y) => G.Adj x y) univ
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  exact_mod_cast h

/-- Robust Norin–Sun for simple graphs. In the hypothesis on each marked
edge, the two terms of `conflictsAt` count conflicts at its two endpoints. -/
theorem exists_cut_robust (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (hSG : S ≤ G) (t : ℝ) (ht : 0 ≤ t)
    (hconf : ∀ u v, S.Adj u v → (conflictsAt G S u v : ℝ) ≤ t) :
    ∃ cut : V → Bool,
      (Nat.card S.edgeSet : ℝ) + Nat.card (internalGraph G cut).edgeSet ≤
        FourPositions.linearBudget t (Fintype.card V) := by
  classical
  let c (u v : V) : ℕ := if S.Adj u v then 2 else if G.Adj u v then 1 else 0
  have hm (u v : V) : mark c u v = if S.Adj u v then 1 else 0 := by
    by_cases hp : S.Adj u v <;> by_cases hq : G.Adj u v <;> simp [mark, c, hp, hq]
  have he (u v : V) : edge c u v = if G.Adj u v then 1 else 0 := by
    by_cases hp : S.Adj u v
    · simp [edge, c, hp, hSG hp]
    · by_cases hq : G.Adj u v <;> simp [edge, c, hp, hq]
  have hw (u v : V) :
      wedgeDegree c u v = ((univ : Finset V).filter (fun w => S.Adj u w ∧ G.Adj v w)).card := by
    unfold wedgeDegree
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro w _
    by_cases hs : S.Adj u w <;> by_cases hg : G.Adj v w <;> simp [hm, he, hs, hg]
  have hf (u v : V) : c u v = 2 ↔ S.Adj u v := by
    by_cases hs : S.Adj u v <;> by_cases hg : G.Adj u v <;> simp [c, hs, hg]
  have hh : FourPositions.BoundedMarking c t := by
    constructor
    · intro u v
      simp [c, G.adj_comm u v, S.adj_comm u v]
    · intro u
      simp [c]
    · intro u v
      unfold c
      split <;> (try split) <;> omega
    · intro u v h
      have := hconf u v ((hf u v).1 h)
      simpa [hw, conflictsAt] using this
  obtain ⟨cut, hc⟩ := FourPositions.robust_norin_sun_linear c t ht hh
  refine ⟨cut, ?_⟩
  have hEq (u v : V) : (FourPositions.orderedCost c cut u v : ℝ) =
      (if (internalGraph G cut).Adj u v then 1 else 0) +
      (if S.Adj u v then 1 else 0) := by
    by_cases hg : G.Adj u v <;> by_cases hs : S.Adj u v <;>
      by_cases hx : cut u = cut v <;>
      norm_num [FourPositions.orderedCost, sameSide, internalGraph, he, hm, hg, hs, hx]
  letI : DecidableRel (internalGraph G cut).Adj := Classical.decRel _
  rw [FourPositions.cutCost] at hc
  simp only [hEq, sum_add_distrib, ordered_edges] at hc
  linarith only [hc]

#print axioms exists_cut_robust

end RobustNorinSun




