module

public import RobustNorinSunSqrt

@[expose] public section

open Finset
open scoped Sym2

namespace RobustNorinSun

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integer deletion threshold, with the exact number of erased marks. -/
theorem exists_cut_integer_threshold (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (hSG : S ≤ G) (k : ℕ) :
    ∃ cut : V → Bool, (Nat.card S.edgeSet : ℝ) + Nat.card (internalGraph G cut).edgeSet ≤
      (Fintype.card V : ℝ)^2/4 + RobustNorinSunDensity.cutConstant * Fintype.card V * k +
      numConflicts G S / ((k : ℝ)+1) := by
  classical
  obtain ⟨U,hU,hdeg,herase⟩ := prune_conflicts_integer (edgeConflict G)
    (edgeConflict_symm G) (edgeConflict_irrefl G) k S.edgeFinset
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
  have hconfH (u v : V) (huv : H.Adj u v) : (conflictsAt G H u v : ℝ) ≤ k := by
    have he : s(u,v) ∈ U := by
      change s(u,v) ∈ H.edgeSet at huv
      change s(u,v) ∈ (U : Set (Sym2 V))
      simpa only [hHU] using huv
    rw [← degree_edgeConflict G H u v huv.ne, heH _]
    exact_mod_cast hdeg _ he
  obtain ⟨c,hc⟩ := exists_cut_robust G H hHG k (by positivity) hconfH
  have hnH : Nat.card H.edgeSet = U.card := by
    rw [Nat.card_eq_fintype_card, ← H.edgeFinset_card, heH _]
  have hnS : Nat.card S.edgeSet = S.edgeFinset.card := by rw [Nat.card_eq_fintype_card, S.edgeFinset_card]
  have hreal : 2 * ((k : ℝ)+1) * ((S.edgeFinset.card : ℝ)-U.card) ≤
      orderedConflicts (edgeConflict G) S.edgeFinset := by
    have h' : (↑(2*(k+1)*(S.edgeFinset.card-U.card)) : ℝ) ≤
        ↑(orderedConflicts (edgeConflict G) S.edgeFinset) := by exact_mod_cast herase
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub (card_le_card hU)] using h'
  have hpay : (S.edgeFinset.card : ℝ)-U.card ≤ numConflicts G S / ((k : ℝ)+1) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ)<(k : ℝ)+1)).2
    unfold numConflicts
    linarith only [hreal]
  rw [hnH, FourPositions.linearBudget] at hc
  refine ⟨c, ?_⟩
  rw [hnS]
  linarith only [hc,hpay]

#print axioms exists_cut_integer_threshold

end RobustNorinSun


