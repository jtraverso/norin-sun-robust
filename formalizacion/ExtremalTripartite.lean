module

public import WeightedBlowup
public import Mathlib.Tactic.FinCases

@[expose] public section

open Finset

namespace RobustNorinSun

variable {V : Type*} [Fintype V]

theorem weightedCut_clones_constant (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ)
    (cut : V → Bool) :
    weightedCut G (fun x => k x) cut =
      Nat.card (internalGraph (clonedGraph G k) (fun x => cut x.1)).edgeSet := by
  classical
  let H := internalGraph G cut
  letI : DecidableRel H.Adj := Classical.decRel _
  have hh : weightedCut G (fun x => k x) cut = markedWeight H (fun x => k x) := by
    unfold weightedCut markedWeight
    congr 1
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases he : G.Adj x y <;> by_cases hc : cut x = cut y <;>
      simp [H, internalGraph, adjWeight, sameSide, he, hc]
  rw [hh, markedWeight_clones H k]
  rfl

/-- The graph with three independent classes of size s and all cross edges. -/
def tripartite (s : ℕ) : SimpleGraph (Clones (fun _ : Fin 3 => s)) :=
  clonedGraph ⊤ (fun _ : Fin 3 => s)

instance (s : ℕ) : DecidableRel (tripartite s).Adj := by
  unfold tripartite
  infer_instance

private theorem sum_three (f : Fin 3 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 := by
  have h : (univ : Finset (Fin 3)) = {0,1,2} := by
    ext i
    fin_cases i <;> decide
  rw [h]
  simp [Finset.sum_insert, add_assoc]

private theorem triangle_cut_choice (c : Fin 3 → Bool) :
    c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
  cases h₀ : c 0 <;> cases h₁ : c 1 <;> cases h₂ : c 2 <;> simp [h₀, h₁, h₂]

private theorem triangle_cost (w : ℝ) (c : Fin 3 → Bool) :
    weightedCut (⊤ : SimpleGraph (Fin 3)) (fun _ => w) c =
      w^2 * ((sameSide (c 0) (c 1) : ℝ) + sameSide (c 0) (c 2) + sameSide (c 1) (c 2)) := by
  unfold weightedCut adjWeight
  simp only [sum_three, SimpleGraph.top_adj]
  have hsym (a b : Bool) : sameSide a b = sameSide b a := by simp [sameSide, eq_comm]
  norm_num [hsym (c 1) (c 0), hsym (c 2) (c 0), hsym (c 2) (c 1)] <;> ring

theorem tripartite_cut_lower (s : ℕ) (c : Clones (fun _ : Fin 3 => s) → Bool) :
    (s : ℝ)^2 ≤ Nat.card (internalGraph (tripartite s) c).edgeSet := by
  obtain ⟨d, hd⟩ := cut_of_clones (⊤ : SimpleGraph (Fin 3)) (fun _ => s) c
  apply le_trans _ hd
  rw [triangle_cost]
  have hside (a b : Bool) : 0 ≤ (sameSide a b : ℝ) := by positivity
  rcases triangle_cut_choice d with h | h | h
  · simp only [h, sameSide, ite_true, Nat.cast_one]
    have hn : 0 ≤ (if d 1 = d 2 then (1 : ℝ) else 0) := by split <;> norm_num
    nlinarith only [mul_nonneg (sq_nonneg (s : ℝ)) hn]
  · have hs : (sameSide (d 0) (d 2) : ℝ) = 1 := by simp [sameSide, h]
    rw [hs]
    nlinarith only [mul_nonneg (sq_nonneg (s : ℝ)) (hside (d 0) (d 1)),
      mul_nonneg (sq_nonneg (s : ℝ)) (hside (d 1) (d 2))]
  · have hs : (sameSide (d 1) (d 2) : ℝ) = 1 := by simp [sameSide, h]
    rw [hs]
    nlinarith only [mul_nonneg (sq_nonneg (s : ℝ)) (hside (d 0) (d 1)),
      mul_nonneg (sq_nonneg (s : ℝ)) (hside (d 0) (d 2))]

theorem tripartite_cut_attains (s : ℕ) :
    ∃ c : Clones (fun _ : Fin 3 => s) → Bool,
      (Nat.card (internalGraph (tripartite s) c).edgeSet : ℝ) = (s : ℝ)^2 := by
  let c (i : Fin 3) := decide (i = 2)
  refine ⟨fun x => c x.1, ?_⟩
  rw [tripartite, ← weightedCut_clones_constant, triangle_cost]
  norm_num [c, sameSide]

theorem tripartite_edges (s : ℕ) :
    (Nat.card (tripartite s).edgeSet : ℝ) = 3*(s : ℝ)^2 := by
  rw [tripartite, ← markedWeight_clones]
  unfold markedWeight adjWeight
  norm_num [sum_three, SimpleGraph.top_adj] <;> ring

theorem tripartite_conflict_degree (s : ℕ) (x y : Clones (fun _ : Fin 3 => s))
    (h : (tripartite s).Adj x y) :
    (conflictsAt (tripartite s) (tripartite s) x y : ℝ) = 2*(s : ℝ) := by
  have hdeg (a b : Fin 3) (h : a ≠ b) :
      weightedDegree (⊤ : SimpleGraph (Fin 3)) ⊤ (fun _ => s) a b = 2*(s : ℝ) := by
    fin_cases a <;> fin_cases b <;>
      first
        | exact (h rfl).elim
        | norm_num [weightedDegree, sum_three, SimpleGraph.top_adj] <;> ring
  change (conflictsAt (clonedGraph ⊤ (fun _ : Fin 3 => s)) (clonedGraph ⊤ (fun _ : Fin 3 => s)) x y : ℝ) = _
  rw [weightedDegree_clones]
  exact hdeg x.1 y.1 h

theorem tripartite_constant_lower (s : ℕ) (hs : 0 < s) (C : ℝ)
    (h : ∃ cut : Clones (fun _ : Fin 3 => s) → Bool,
      (Nat.card (tripartite s).edgeSet : ℝ) + Nat.card (internalGraph (tripartite s) cut).edgeSet ≤
        (3*(s : ℝ))^2/4 + C*(3*(s : ℝ))*(2*(s : ℝ))) :
    7/24 ≤ C := by
  obtain ⟨cut,hcut⟩ := h
  rw [tripartite_edges] at hcut
  have hl := tripartite_cut_lower s cut
  have hsp : 0 < (s : ℝ) := by exact_mod_cast hs
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hsp)
  nlinarith only [hcut, hl]

#print axioms tripartite_cut_lower
#print axioms tripartite_cut_attains
#print axioms tripartite_conflict_degree
#print axioms tripartite_constant_lower

end RobustNorinSun



