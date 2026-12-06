module

public import ThresholdMoments
public import ConflictWedgeCount

@[expose] public section

open Finset Set MeasureTheory
open scoped Sym2

namespace RobustNorinSun

variable {V : Type*} [Fintype V] [DecidableEq V]

def keepGraph (G : SimpleGraph V) (z : Sym2 V → ℝ) (a : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ z s(x,y) ≤ 1-2*a
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [Sym2.eq_swap (a := y) (b := x)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def markGraph (G : SimpleGraph V) (z : Sym2 V → ℝ) (a : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ z s(x,y) < a
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [Sym2.eq_swap (a := y) (b := x)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable def deletionAt (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) (a : ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, Threshold.deleted (z e) a

noncomputable def marksAt (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) (a : ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, Threshold.marked (z e) a

noncomputable def priceWedge (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Sym2 V → ℝ) (v w x : V) (a : ℝ) : ℝ :=
  if G.Adj v w ∧ G.Adj v x ∧ G.Adj w x then Threshold.wedge (z s(v,w)) (z s(v,x)) (z s(w,x)) a else 0

noncomputable def wedgeAt (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) (a : ℝ) : ℝ :=
  (∑ v, ∑ w, ∑ x, priceWedge G z v w x a)/2

noncomputable def dualSlack (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → V → V → ℝ) : ℝ :=
  (∑ v, ∑ w, ∑ x, if G.Adj v w ∧ G.Adj v x ∧ G.Adj w x then u v w x else 0)/6

theorem mark_count (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) (a : ℝ)
    [DecidableRel (markGraph G z a).Adj] :
    (Nat.card (markGraph G z a).edgeSet : ℝ) = marksAt G z a := by
  classical
  have he : (markGraph G z a).edgeFinset = G.edgeFinset.filter (fun e => z e < a) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl
  unfold marksAt Threshold.marked
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, he, card_filter]
  push_cast
  rfl

theorem restore_deleted_cost (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Sym2 V → ℝ) (a : ℝ) (cut : V → Bool) :
    (Nat.card (internalGraph G cut).edgeSet : ℝ) ≤
      Nat.card (internalGraph (keepGraph G z a) cut).edgeSet + deletionAt G z a := by
  classical
  let H := internalGraph G cut
  let H' := internalGraph (keepGraph G z a) cut
  letI : DecidableRel H.Adj := Classical.decRel _
  letI : DecidableRel H'.Adj := Classical.decRel _
  change (Nat.card H.edgeSet : ℝ) ≤ Nat.card H'.edgeSet + deletionAt G z a
  rw [← ordered_card_edges H, ← ordered_card_edges H']
  have hd := sum_sym2_edges G (fun e => Threshold.deleted (z e) a)
  change _ = 2 * deletionAt G z a at hd
  have hs : (∑ x, ∑ y, if H.Adj x y then (1 : ℝ) else 0) ≤
      ∑ x, ∑ y, ((if H'.Adj x y then (1 : ℝ) else 0) +
        (if G.Adj x y then Threshold.deleted (z s(x,y)) a else 0)) := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    by_cases hg : G.Adj x y <;> by_cases hc : cut x = cut y <;>
      by_cases hz : z s(x,y) ≤ 1-2*a <;>
      norm_num [H, H', internalGraph, keepGraph, Threshold.deleted, hg, hc, hz,
        not_lt_of_ge, lt_of_not_ge]
  simp only [sum_add_distrib, hd] at hs
  linarith only [hs]

theorem threshold_conflicts (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Sym2 V → ℝ) (a : ℝ) [DecidableRel (keepGraph G z a).Adj]
    [DecidableRel (markGraph G z a).Adj] :
    numConflicts (keepGraph G z a) (markGraph G z a) = wedgeAt G z a := by
  rw [numConflicts_wedges]
  unfold wedgeAt
  congr 1
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro x _
  by_cases h : G.Adj v w ∧ G.Adj v x ∧ G.Adj w x
  · simp [markGraph, keepGraph, priceWedge, Threshold.wedge, h, h.1, h.2.1, h.2.2]
  · have hn : ¬ ((markGraph G z a).Adj v w ∧ (markGraph G z a).Adj v x ∧
        (keepGraph G z a).Adj w x) := fun hp => h ⟨hp.1.1,hp.2.1.1,hp.2.2.1⟩
    simp [priceWedge, h, hn]

theorem average_wedgeAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Sym2 V → ℝ) (u : V → V → V → ℝ)
    (hz : ∀ e ∈ G.edgeFinset, 0 ≤ z e)
    (hu : ∀ v w x, G.Adj v w → G.Adj v x → G.Adj w x →
      0 ≤ u v w x ∧ 1 ≤ z s(v,w) + z s(v,x) + z s(w,x) + u v w x) :
    Threshold.average (wedgeAt G z) ≤ (9/2)*dualSlack G u := by
  have hi (v w x : V) : Integrable (priceWedge G z v w x) Threshold.law := by
    unfold priceWedge
    split
    · exact Threshold.integrable_wedge _ _ _
    · exact integrable_const _
  have havg : Threshold.average (wedgeAt G z) =
      (1/2)*(∑ v, ∑ w, ∑ x, Threshold.average (priceWedge G z v w x)) := by
    rw [show wedgeAt G z = fun a => (1/2)*(∑ v, ∑ w, ∑ x, priceWedge G z v w x a) by
      funext a; unfold wedgeAt; ring, Threshold.average_mul]
    congr 1
    rw [Threshold.average_sum _ _ (fun v _ => integrable_finsetSum _ (fun w _ =>
      integrable_finsetSum _ (fun x _ => hi v w x)))]
    congr with v
    rw [Threshold.average_sum _ _ (fun w _ => integrable_finsetSum _ (fun x _ => hi v w x))]
    congr with w
    exact Threshold.average_sum _ _ (fun x _ => hi v w x)
  have hpoint (v w x : V) : Threshold.average (priceWedge G z v w x) ≤
      (3/2) * (if G.Adj v w ∧ G.Adj v x ∧ G.Adj w x then u v w x else 0) := by
    unfold priceWedge
    split
    next h =>
      have hh := hu v w x h.1 h.2.1 h.2.2
      have hw := Threshold.average_wedge (z s(v,w)) (z s(v,x)) (z s(w,x)) (u v w x)
        (hz _ (SimpleGraph.mem_edgeFinset.mpr (show s(v,w) ∈ G.edgeSet from h.1))) hh.1 hh.2
      linarith only [hw]
    next => simp [Threshold.average_const]
  have h := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
    sum_le_sum (s := (univ : Finset V)) (fun w _ =>
      sum_le_sum (s := (univ : Finset V)) (fun x _ => hpoint v w x)))
  simp only [← mul_sum] at h
  rw [havg]
  unfold dualSlack
  linarith only [h]

theorem threshold_wedge_integrable (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) :
    Integrable (wedgeAt G z) Threshold.law := by
  have hi (v w x : V) : Integrable (priceWedge G z v w x) Threshold.law := by
    unfold priceWedge
    split
    · exact Threshold.integrable_wedge _ _ _
    · exact integrable_const _
  rw [show wedgeAt G z = fun a => (1/2)*(∑ v, ∑ w, ∑ x, priceWedge G z v w x a) by
    funext a; unfold wedgeAt; ring]
  exact
    (integrable_finsetSum univ (fun v _ =>
      integrable_finsetSum univ (fun w _ =>
        integrable_finsetSum univ (fun x _ => hi v w x)))).const_mul (1/2 : ℝ)

/-- The price-cut inequality for feasible capped dual prices. The slack
variables are summed over ordered triples and divided by six, so a slack
constant on each triangle is counted once. -/
theorem exists_cut_capped_prices (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : ℝ) (hκ : 0 < κ) (z : Sym2 V → ℝ) (u : V → V → V → ℝ)
    (hz : ∀ e ∈ G.edgeFinset, z e ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ v w x, G.Adj v w → G.Adj v x → G.Adj w x →
      0 ≤ u v w x ∧ 1 ≤ z s(v,w) + z s(v,x) + z s(w,x) + u v w x) :
    ∃ cut : V → Bool, (Nat.card (internalGraph G cut).edgeSet : ℝ) ≤
      (Fintype.card V : ℝ)^2/4 - G.edgeFinset.card +
      3*((∑ e ∈ G.edgeFinset, z e) + κ*dualSlack G u) -
      (∑ e ∈ G.edgeFinset, max (3*z e-1) 0)/2 +
      3*RobustNorinSunDensity.cutConstant*Fintype.card V/(2*κ) := by
  classical
  let n : ℝ := Fintype.card V
  let A := RobustNorinSunDensity.cutConstant*n
  let d := deletionAt G z
  let m := marksAt G z
  let q := wedgeAt G z
  let b (c : V → Bool) : ℝ := Nat.card (internalGraph G c).edgeSet
  obtain ⟨cut, _, hcut⟩ := exists_min_image (univ : Finset (V → Bool)) b ⟨fun _ => false, mem_univ _⟩
  have hCn := RobustNorinSunDensity.cut_constant_bounds.1
  have hA : 0 ≤ A := mul_nonneg (by linarith only [hCn]) (by positivity)
  have hpoint (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) (1/3)) :
      b cut ≤ n^2/4 + d a - m a + 3*A/(2*κ) + (2*κ/3)*q a := by
    let H := keepGraph G z a
    let T := markGraph G z a
    letI : DecidableRel H.Adj := Classical.decRel _
    letI : DecidableRel T.Adj := Classical.decRel _
    have hTH : T ≤ H := by
      intro x y hxy
      exact ⟨hxy.1, by linarith only [hxy.2, ha.2]⟩
    obtain ⟨c,hc⟩ := exists_cut_sqrt H T hTH
    rw [mark_count G z a, threshold_conflicts G z a] at hc
    have hd := restore_deleted_cost G z a c
    have hmin := hcut c (mem_univ _)
    change m a + (Nat.card (internalGraph H c).edgeSet : ℝ) ≤ n^2/4 + 2*Real.sqrt (A*q a) at hc
    have hq : 0 ≤ q a := by
      unfold q wedgeAt
      apply div_nonneg _ (by norm_num)
      apply sum_nonneg
      intro v _
      apply sum_nonneg
      intro w _
      apply sum_nonneg
      intro x _
      unfold priceWedge Threshold.wedge
      split <;> (try split) <;> norm_num
    have hβ : 0 < 2*κ/3 := by positivity
    have hs : Real.sqrt (A*q a)^2 = A*q a := Real.sq_sqrt (mul_nonneg hA hq)
    have hexpr : 2*Real.sqrt (A*q a) ≤ 3*A/(2*κ) + (2*κ/3)*q a := by
      by_cases hq0 : q a = 0
      · simp [hq0]
        exact div_nonneg (by positivity) (by positivity)
      · have hp : 0 < q a := lt_of_le_of_ne hq (Ne.symm hq0)
        have hprod : 0 ≤ (Real.sqrt (A*q a) - (2*κ/3)*q a)^2 := sq_nonneg _
        -- The same square gives the tangent bound after division by the positive mass.
        have ht : 2*Real.sqrt (A*q a) * ((2*κ/3)*q a) ≤
            A*q a + ((2*κ/3)*q a)^2 := by nlinarith only [hprod, hs]
        have hident : (3*A/(2*κ) + (2*κ/3)*q a) * ((2*κ/3)*q a) =
            A*q a + ((2*κ/3)*q a)^2 := by field_simp [hκ.ne'] <;> ring
        rwa [← hident, mul_le_mul_iff_of_pos_right (mul_pos hβ hp)] at ht
    change b c ≤ (Nat.card (internalGraph H c).edgeSet : ℝ) + d a at hd
    linarith only [hc, hd, hmin, hexpr]
  have id : Integrable d Threshold.law :=
    integrable_finsetSum _ (fun e _ => Threshold.integrable_deleted (z e))
  have im : Integrable m Threshold.law :=
    integrable_finsetSum _ (fun e _ => Threshold.integrable_marked (z e))
  have iq : Integrable q Threshold.law := threshold_wedge_integrable G z
  have ic (v : ℝ) : Integrable (fun _ : ℝ => v) Threshold.law := integrable_const _
  let f₁ (a : ℝ) := n^2/4 + d a
  let f₂ (a : ℝ) := f₁ a - m a
  let f₃ (a : ℝ) := f₂ a + 3*A/(2*κ)
  have h₁ : Integrable f₁ Threshold.law := (ic _).add id
  have h₂ : Integrable f₂ Threshold.law := h₁.sub im
  have h₃ : Integrable f₃ Threshold.law := h₂.add (ic _)
  have hv := Threshold.average_mono (ic (b cut)) (h₃.add (iq.const_mul (2*κ/3))) hpoint
  change Threshold.average (fun _ => b cut) ≤
    Threshold.average (fun a => f₃ a + (2*κ/3)*q a) at hv
  rw [Threshold.average_const, Threshold.average_add h₃ (iq.const_mul (2*κ/3)),
    Threshold.average_mul] at hv
  unfold f₃ at hv
  rw [Threshold.average_add h₂ (ic _), Threshold.average_const] at hv
  unfold f₂ at hv
  rw [Threshold.average_sub h₁ im] at hv
  unfold f₁ at hv
  rw [Threshold.average_add (ic _) id, Threshold.average_const] at hv
  have hD : Threshold.average d = (∑ e ∈ G.edgeFinset, max (3*z e-1) 0)/2 := by
    unfold d deletionAt
    rw [Threshold.average_sum _ _ (fun e _ => Threshold.integrable_deleted (z e)), div_eq_mul_inv, sum_mul]
    exact sum_congr rfl (fun e he => by rw [Threshold.average_deleted _ (hz e he).2, div_eq_mul_inv])
  have hM : Threshold.average m =
      G.edgeFinset.card - 3*(∑ e ∈ G.edgeFinset, z e) + ∑ e ∈ G.edgeFinset, max (3*z e-1) 0 := by
    unfold m marksAt
    rw [Threshold.average_sum _ _ (fun e _ => Threshold.integrable_marked (z e))]
    rw [sum_congr rfl (fun e he => Threshold.average_marked _ (hz e he).1)]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  have hQ := average_wedgeAt G z u (fun e he => (hz e he).1) hu
  have hQ' := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 2*κ/3)
  rw [hD, hM] at hv
  refine ⟨cut, ?_⟩
  change b cut ≤ _
  change (2*κ/3)*Threshold.average q ≤ _ at hQ'
  dsimp only [n, A] at hv
  apply hv.trans
  calc
    _ ≤ (Fintype.card V : ℝ)^2/4 +
          (∑ e ∈ G.edgeFinset, max (3*z e-1) 0)/2 -
          ((G.edgeFinset.card : ℝ) - 3*(∑ e ∈ G.edgeFinset, z e) +
            ∑ e ∈ G.edgeFinset, max (3*z e-1) 0) +
          3*(RobustNorinSunDensity.cutConstant * Fintype.card V)/(2*κ) +
          (2*κ/3)*((9/2)*dualSlack G u) :=
        add_le_add le_rfl hQ'
    _ = _ := by ring

#print axioms exists_cut_capped_prices

end RobustNorinSun






