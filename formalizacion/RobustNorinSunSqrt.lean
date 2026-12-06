module

public import RobustNorinSunGraph
public import ConflictPruning

@[expose] public section

open Finset
open scoped Sym2

namespace RobustNorinSun

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two edge pairs conflict when their common endpoint completes a triangle. -/
noncomputable def edgeConflict (G : SimpleGraph V) (e f : Sym2 V) : Bool :=
  @decide (∃ x y z : V, e = s(x,y) ∧ f = s(x,z) ∧ G.Adj y z) (Classical.propDecidable _)

theorem edgeConflict_symm (G : SimpleGraph V) (e f : Sym2 V) :
    edgeConflict G e f = edgeConflict G f e := by
  unfold edgeConflict
  congr 1
  exact propext ⟨fun ⟨x,y,z,he,hf,h⟩ => ⟨x,z,y,hf,he,h.symm⟩,
    fun ⟨x,y,z,hf,he,h⟩ => ⟨x,z,y,he,hf,h.symm⟩⟩

private theorem pair_iff (a b x y : V) :
    s(a,b) = s(x,y) ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  simpa only [Prod.mk.injEq, Prod.swap_prod_mk] using
    (@Sym2.mk_eq_mk_iff V (a,b) (x,y))

private theorem edgeConflict_iff (G : SimpleGraph V) (e f : Sym2 V) :
    edgeConflict G e f = true ↔ ∃ x y z : V, e = s(x,y) ∧ f = s(x,z) ∧ G.Adj y z := by
  classical
  simp only [edgeConflict, decide_eq_true_eq]

theorem edgeConflict_irrefl (G : SimpleGraph V) (e : Sym2 V) :
    edgeConflict G e e = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  obtain ⟨x,y,z,he,hf,h⟩ := (edgeConflict_iff _ _ _).1 htrue
  rcases (pair_iff x y x z).1 (he.symm.trans hf) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact G.loopless.irrefl _ h

private def incidentEmbedding (u : V) : V ↪ Sym2 V :=
  ⟨fun w => s(u,w), fun a b h => by
    rcases (pair_iff u a u b).1 h with ⟨_, ha⟩ | ⟨ha, hb⟩
    · exact ha
    · exact hb.trans ha⟩

theorem degree_edgeConflict (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (u v : V) (huv : u ≠ v) :
    degree (edgeConflict G) S.edgeFinset s(u,v) = conflictsAt G S u v := by
  classical
  let A := (univ : Finset V).filter (fun w => S.Adj u w ∧ G.Adj v w)
  let B := (univ : Finset V).filter (fun w => S.Adj v w ∧ G.Adj u w)
  let fa := incidentEmbedding u
  let fb := incidentEmbedding v
  have hdis : Disjoint (A.map fa) (B.map fb) := by
    rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨x, hx, rfl⟩ := mem_map.mp he
    obtain ⟨y, hy, he⟩ := mem_map.mp hf
    change s(v,y) = s(u,x) at he
    rcases (pair_iff v y u x).1 he with ⟨h, _⟩ | ⟨h, _⟩
    · exact huv h.symm
    · have hx' := (mem_filter.mp hx).2.2
      exact G.loopless.irrefl _ (h ▸ hx')
  have hset : S.edgeFinset.filter (fun e => edgeConflict G s(u,v) e) = A.map fa ∪ B.map fb := by
    ext e
    simp only [mem_filter, mem_union, mem_map, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨he, hc⟩
      rw [edgeConflict_iff] at hc
      obtain ⟨x,y,z,hy,hz,hg⟩ := hc
      rcases (pair_iff u v x y).1 hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨z, mem_filter.mpr ⟨mem_univ _, ⟨by simpa [hz] using he, hg⟩⟩, hz.symm⟩
      · exact Or.inr ⟨z, mem_filter.mpr ⟨mem_univ _, ⟨by simpa [hz] using he, hg⟩⟩, hz.symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
        refine ⟨show s(u,x) ∈ S.edgeSet from ha, ?_⟩
        exact (edgeConflict_iff _ _ _).2 ⟨u,v,x,rfl,rfl,hb⟩
      · obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
        refine ⟨show s(v,x) ∈ S.edgeSet from ha, ?_⟩
        exact (edgeConflict_iff _ _ _).2 ⟨v,u,x,Sym2.eq_swap,rfl,hb⟩
  unfold degree conflictAt
  change (∑ e ∈ S.edgeFinset, if edgeConflict G s(u,v) e then 1 else 0) = A.card+B.card
  rw [sum_boole, hset, card_union_of_disjoint hdis, card_map, card_map]
  norm_cast

/-- The conflict count is half the ordered sum of degrees on the marked
edge set. Each pair of distinct marked edges sharing a triangle counts once. -/
noncomputable def numConflicts (G S : SimpleGraph V) [DecidableRel S.Adj] : ℝ :=
  (orderedConflicts (edgeConflict G) S.edgeFinset : ℝ)/2

theorem exists_cut_sqrt (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (hSG : S ≤ G) :
    ∃ cut : V → Bool, (Nat.card S.edgeSet : ℝ) + Nat.card (internalGraph G cut).edgeSet ≤
      (Fintype.card V : ℝ)^2/4 +
      2*Real.sqrt (RobustNorinSunDensity.cutConstant * Fintype.card V * numConflicts G S) := by
  classical
  let n : ℝ := Fintype.card V
  let A := RobustNorinSunDensity.cutConstant*n
  let cost (cut : V → Bool) : ℝ := Nat.card (internalGraph G cut).edgeSet
  obtain ⟨cut, _, hcut⟩ := exists_min_image (univ : Finset (V → Bool)) cost
    ⟨fun _ => false, mem_univ _⟩
  have hC := RobustNorinSunDensity.cut_constant_bounds.1
  by_cases hn : n = 0
  · obtain ⟨d, hd⟩ := exists_cut_robust G S hSG 0 (by norm_num) (fun u _ _ => by
      have hpos : 0 < n := by
        haveI : Nonempty V := ⟨u⟩
        dsimp only [n]
        exact_mod_cast (Fintype.card_pos (α := V))
      exact (hpos.ne' hn).elim)
    refine ⟨d, ?_⟩
    change _ ≤ n^2/4 + 2*Real.sqrt (RobustNorinSunDensity.cutConstant*n*numConflicts G S)
    change _ ≤ n^2/4 + RobustNorinSunDensity.cutConstant*n*0 at hd
    simpa only [hn, mul_zero, zero_mul, Real.sqrt_zero, add_zero] using hd
  have hA : 0 < A := mul_pos (by linarith only [hC]) (lt_of_le_of_ne (by positivity) (Ne.symm hn))
  have hS : (Nat.card S.edgeSet : ℝ) = S.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  refine ⟨cut, ?_⟩
  rw [hS]
  apply square_root_of_linear (edgeConflict G) (edgeConflict_symm G) (edgeConflict_irrefl G)
    A (cost cut) (n^2/4) hA S.edgeFinset
  intro U hU a ha hdeg
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (U : Set (Sym2 V))
  letI : DecidableRel H.Adj := Classical.decRel _
  have hHU : H.edgeSet = (U : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    constructor
    · exact fun he => he.1
    · exact fun he => ⟨he, S.not_isDiag_of_mem_edgeFinset (hU he)⟩
  have heH (inst : Fintype H.edgeSet) : @SimpleGraph.edgeFinset V H inst = U := by
    exact Finset.coe_injective ((@SimpleGraph.coe_edgeFinset V H inst).trans hHU)
  have hHG : H ≤ G := by
    intro u v hv
    change s(u,v) ∈ H.edgeSet at hv
    rw [hHU] at hv
    exact hSG (show S.Adj u v from SimpleGraph.mem_edgeFinset.mp (hU hv))
  have hconfH (u v : V) (huv : H.Adj u v) : (conflictsAt G H u v : ℝ) ≤ a := by
    have he : s(u,v) ∈ U := by
      change s(u,v) ∈ H.edgeSet at huv
      change s(u,v) ∈ (U : Set (Sym2 V))
      simpa only [hHU] using huv
    rw [← degree_edgeConflict G H u v huv.ne, heH _]
    exact hdeg _ he
  obtain ⟨d, hd⟩ := exists_cut_robust G H hHG a ha hconfH
  have hnH : Nat.card H.edgeSet = U.card := by
    rw [Nat.card_eq_fintype_card, ← H.edgeFinset_card, heH _]
  rw [hnH] at hd
  have hle := hcut d (mem_univ d)
  change (U.card : ℝ) + cost d ≤ n^2/4 + A*a at hd
  linarith only [hd, hle]

#print axioms exists_cut_sqrt


/-- Combined linear and square-root estimates for the same marked graph. -/
theorem exists_cut_robust_min (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (hSG : S ≤ G) (t : ℝ) (ht : 0 ≤ t)
    (hconf : ∀ u v, S.Adj u v → (conflictsAt G S u v : ℝ) ≤ t) :
    ∃ cut : V → Bool, (Nat.card S.edgeSet : ℝ) + Nat.card (internalGraph G cut).edgeSet ≤
      (Fintype.card V : ℝ)^2/4 + min
        (RobustNorinSunDensity.cutConstant * Fintype.card V * t)
        (2*Real.sqrt (RobustNorinSunDensity.cutConstant * Fintype.card V * numConflicts G S)) := by
  by_cases h : RobustNorinSunDensity.cutConstant * Fintype.card V * t ≤
      2*Real.sqrt (RobustNorinSunDensity.cutConstant * Fintype.card V * numConflicts G S)
  · rw [min_eq_left h]
    exact exists_cut_robust G S hSG t ht hconf
  · rw [min_eq_right (le_of_not_ge h)]
    exact exists_cut_sqrt G S hSG

#print axioms exists_cut_robust_min

end RobustNorinSun




