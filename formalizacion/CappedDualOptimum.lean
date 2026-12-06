module

public import CappedPriceCut
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Finset Set
open scoped Sym2

namespace RobustNorinSun

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def leastSlack (z : Sym2 V → ℝ) (v w x : V) : ℝ :=
  max (1 - (z s(v,w) + z s(v,x) + z s(w,x))) 0

noncomputable def cappedPriceObjective (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : ℝ) (z : Sym2 V → ℝ) : ℝ :=
  (∑ e ∈ G.edgeFinset, z e) + κ*dualSlack G (leastSlack z)

def cappedPriceBox (V : Type*) : Set (Sym2 V → ℝ) :=
  Icc 0 1

noncomputable def cappedDualValue (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ) : ℝ :=
  sInf (cappedPriceObjective G κ '' cappedPriceBox V)

private theorem cappedPriceObjective_cont (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ) :
    Continuous (cappedPriceObjective G κ) := by
  unfold cappedPriceObjective dualSlack
  apply Continuous.add
  · exact continuous_finsetSum _ (fun e _ => continuous_apply e)
  · apply continuous_const.mul
    apply Continuous.div_const
    apply continuous_finsetSum
    intro v _
    apply continuous_finsetSum
    intro w _
    apply continuous_finsetSum
    intro x _
    split
    · unfold leastSlack
      exact (continuous_const.sub (((continuous_apply s(v,w)).add
        (continuous_apply s(v,x))).add (continuous_apply s(w,x)))).max continuous_const
    · exact continuous_const

theorem cappedDualValue_attained (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ) :
    ∃ z ∈ cappedPriceBox V, cappedPriceObjective G κ z = cappedDualValue G κ := by
  have hbox : IsCompact (cappedPriceBox V) := isCompact_Icc
  have hn : (cappedPriceBox V).Nonempty := ⟨0, by
    show (0 : Sym2 V → ℝ) ≤ 0 ∧ (0 : Sym2 V → ℝ) ≤ 1
    exact ⟨le_rfl, fun _ => zero_le_one⟩⟩
  obtain ⟨z, hz, hmin⟩ := hbox.exists_isMinOn hn (cappedPriceObjective_cont G κ).continuousOn
  refine ⟨z,hz,?_⟩
  symm
  exact (show IsLeast (cappedPriceObjective G κ '' cappedPriceBox V) (cappedPriceObjective G κ z)
    from ⟨mem_image_of_mem _ hz, by rintro _ ⟨p,hp,rfl⟩; exact hmin hp⟩).csInf_eq

/-- The price-cut bound at an attained minimum of the capped dual. -/
theorem exists_cut_capped_dual (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ z ∈ cappedPriceBox V, cappedPriceObjective G κ z = cappedDualValue G κ ∧
      ∃ cut : V → Bool, (Nat.card (internalGraph G cut).edgeSet : ℝ) ≤
        (Fintype.card V : ℝ)^2/4 - G.edgeFinset.card +
        3*cappedDualValue G κ - (∑ e ∈ G.edgeFinset, max (3*z e-1) 0)/2 +
        3*RobustNorinSunDensity.cutConstant*Fintype.card V/(2*κ) := by
  obtain ⟨z,hz,hmin⟩ := cappedDualValue_attained G κ
  have hfeasible (v w x : V) : 0 ≤ leastSlack z v w x ∧
      1 ≤ z s(v,w) + z s(v,x) + z s(w,x) + leastSlack z v w x := by
    unfold leastSlack
    exact ⟨le_max_right _ _, by linarith only [le_max_left (1-(z s(v,w)+z s(v,x)+z s(w,x))) (0 : ℝ)]⟩
  obtain ⟨cut,hcut⟩ := exists_cut_capped_prices G κ hκ z (leastSlack z)
    (fun e _ => ⟨hz.1 e,hz.2 e⟩) (fun v w x _ _ _ => hfeasible v w x)
  refine ⟨z,hz,hmin,cut,?_⟩
  rw [← hmin]
  exact hcut

#print axioms cappedDualValue_attained
#print axioms exists_cut_capped_dual


/-- Clipping prices at one and replacing the slacks by their least feasible
values never increases the cost of a nonnegative feasible dual solution. -/
theorem cappedDualValue_le_feasible (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : ℝ) (hκ : 0 ≤ κ) (z : Sym2 V → ℝ) (u : V → V → V → ℝ)
    (hz : ∀ e ∈ G.edgeFinset, 0 ≤ z e)
    (hu : ∀ v w x, G.Adj v w → G.Adj v x → G.Adj w x →
      0 ≤ u v w x ∧ 1 ≤ z s(v,w) + z s(v,x) + z s(w,x) + u v w x) :
    cappedDualValue G κ ≤ (∑ e ∈ G.edgeFinset, z e) + κ*dualSlack G u := by
  classical
  let p (e : Sym2 V) := max 0 (min (z e) 1)
  have hp : p ∈ cappedPriceBox V :=
    ⟨fun e => le_max_left .., fun e => max_le zero_le_one (min_le_right ..)⟩
  have hp_nonneg (e : Sym2 V) : 0 ≤ p e := hp.1 e
  have hp_le (e : Sym2 V) (he : e ∈ G.edgeFinset) : p e ≤ z e :=
    max_le (hz e he) (min_le_left ..)
  have hsum : (∑ e ∈ G.edgeFinset, p e) ≤ ∑ e ∈ G.edgeFinset, z e :=
    sum_le_sum (fun e he => hp_le e he)
  have hslack (v w x : V) (h₁ : G.Adj v w) (h₂ : G.Adj v x) (h₃ : G.Adj w x) :
      leastSlack p v w x ≤ u v w x := by
    obtain ⟨hu₀, hu₁⟩ := hu v w x h₁ h₂ h₃
    unfold leastSlack
    apply max_le _ hu₀
    have hhigh (e : Sym2 V) (h : 1 ≤ z e) : p e = 1 := by simp [p, min_eq_right h]
    have hlow (e : Sym2 V) (he : e ∈ G.edgeFinset) (h : z e ≤ 1) : p e = z e := by
      simp [p, min_eq_left h, max_eq_right (hz e he)]
    by_cases a : 1 ≤ z s(v,w)
    · rw [hhigh _ a]
      linarith only [hp_nonneg s(v,x), hp_nonneg s(w,x), hu₀]
    by_cases b : 1 ≤ z s(v,x)
    · rw [hhigh _ b]
      linarith only [hp_nonneg s(v,w), hp_nonneg s(w,x), hu₀]
    by_cases c : 1 ≤ z s(w,x)
    · rw [hhigh _ c]
      linarith only [hp_nonneg s(v,w), hp_nonneg s(v,x), hu₀]
    rw [hlow _ (SimpleGraph.mem_edgeFinset.mpr (show s(v,w) ∈ G.edgeSet from h₁)) (le_of_not_ge a),
      hlow _ (SimpleGraph.mem_edgeFinset.mpr (show s(v,x) ∈ G.edgeSet from h₂)) (le_of_not_ge b),
      hlow _ (SimpleGraph.mem_edgeFinset.mpr (show s(w,x) ∈ G.edgeSet from h₃)) (le_of_not_ge c)]
    linarith only [hu₁]
  have hU : dualSlack G (leastSlack p) ≤ dualSlack G u := by
    unfold dualSlack
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro v _
    apply sum_le_sum
    intro w _
    apply sum_le_sum
    intro x _
    split
    next h => exact hslack v w x h.1 h.2.1 h.2.2
    next => rfl
  have hnonneg (q : Sym2 V → ℝ) (hq : q ∈ cappedPriceBox V) :
      0 ≤ cappedPriceObjective G κ q := by
    unfold cappedPriceObjective dualSlack
    apply add_nonneg (sum_nonneg (fun e _ => hq.1 e))
    apply mul_nonneg hκ
    apply div_nonneg _ (by norm_num)
    apply sum_nonneg
    intro v _
    apply sum_nonneg
    intro w _
    apply sum_nonneg
    intro x _
    split
    · exact le_max_right _ _
    · rfl
  have hb : BddBelow (cappedPriceObjective G κ '' cappedPriceBox V) :=
    ⟨0, by rintro _ ⟨q,hq,rfl⟩; exact hnonneg q hq⟩
  exact (csInf_le hb (mem_image_of_mem _ hp)).trans
    (add_le_add hsum (mul_le_mul_of_nonneg_left hU hκ))

#print axioms cappedDualValue_le_feasible

end RobustNorinSun


