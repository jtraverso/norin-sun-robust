module

public import RobustNorinSunSqrt

@[expose] public section

open Finset
open scoped Sym2

namespace RobustNorinSun

variable {V : Type*} [Fintype V]

/-- Summing a function of the underlying edge over both orientations. -/
theorem sum_sym2_edges (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℝ) :
    (∑ u, ∑ v, if G.Adj u v then f s(u,v) else 0) = 2 * ∑ e ∈ G.edgeFinset, f e := by
  classical
  let A := (univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  let e (p : V × V) : Sym2 V := s(p.1,p.2)
  have hmaps : ∀ p ∈ A, e p ∈ G.edgeFinset := by
    intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr (show e p ∈ G.edgeSet from (mem_filter.mp hp).2)
  have hfiber (b : Sym2 V) (hb : b ∈ G.edgeFinset) :
      (A.filter (fun p => e p = b)).card = 2 := by
    induction b using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp hb
      have hh : A.filter (fun p => e p = s(x,y)) = {(x,y),(y,x)} := by
        ext ⟨a,b⟩
        have he : e (a,b) = s(x,y) ↔ (a,b) = (x,y) ∨ (a,b) = (y,x) := by
          simpa only [e, Prod.swap_prod_mk] using (@Sym2.mk_eq_mk_iff V (a,b) (x,y))
        simp only [mem_filter, A, mem_univ, true_and, he, mem_insert, mem_singleton]
        constructor
        · exact And.right
        · rintro (hp | hp)
          · cases hp
            exact ⟨hxy, Or.inl rfl⟩
          · cases hp
            exact ⟨hxy.symm, Or.inr rfl⟩
      rw [hh, card_insert_of_notMem]
      · simp
      · simp [hxy.ne, Ne.symm hxy.ne]
  calc
    _ = ∑ p ∈ A, f (e p) := by simp [A, e, sum_filter, Fintype.sum_prod_type]
    _ = ∑ b ∈ G.edgeFinset, ∑ p ∈ A.filter (fun p => e p = b), f (e p) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      calc
        _ = ∑ _ ∈ A.filter (fun p => e p = b), f b :=
          sum_congr rfl (fun p hp => congrArg f (mem_filter.mp hp).2)
        _ = _ := by simp [hfiber b hb, nsmul_eq_mul]

/-- Total unordered conflicts expressed as a sum over ordered marked wedges. -/
theorem numConflicts_wedges (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj] :
    numConflicts G S =
      (∑ u, ∑ v, ∑ w, if S.Adj u v ∧ S.Adj u w ∧ G.Adj v w then (1 : ℝ) else 0)/2 := by
  classical
  let f (e : Sym2 V) : ℝ := degree (edgeConflict G) S.edgeFinset e
  have hsum := sum_sym2_edges S f
  have hdot (u v : V) :
      (if S.Adj u v then f s(u,v) else 0) =
      (∑ w, if S.Adj u v ∧ S.Adj u w ∧ G.Adj v w then (1 : ℝ) else 0) +
      (∑ w, if S.Adj u v ∧ S.Adj v w ∧ G.Adj u w then (1 : ℝ) else 0) := by
    by_cases h : S.Adj u v
    · simp only [h, if_true, true_and, f, degree_edgeConflict G S u v h.ne, conflictsAt,
        Nat.cast_add, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    · simp [h]
  simp only [hdot, sum_add_distrib] at hsum
  have hswap :
      (∑ u, ∑ v, ∑ w, if S.Adj u v ∧ S.Adj v w ∧ G.Adj u w then (1 : ℝ) else 0) =
        ∑ u, ∑ v, ∑ w, if S.Adj u v ∧ S.Adj u w ∧ G.Adj v w then (1 : ℝ) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    simp only [S.adj_comm v u]
  rw [hswap] at hsum
  unfold numConflicts orderedConflicts
  push_cast
  change (∑ b ∈ S.edgeFinset, f b)/2 = _
  linarith only [hsum]

#print axioms numConflicts_wedges

theorem ordered_card_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x, ∑ y, if G.Adj x y then (1 : ℝ) else 0)/2 = Nat.card G.edgeSet := by
  have h := sum_sym2_edges G (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  linarith only [h]

end RobustNorinSun



