module

public import CappedPriceCut
public import IntegerConflictCut
public import RobustNorinSunOptimization
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

open Finset MeasureTheory
open scoped Sym2

namespace RobustNorinSun

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def supportAt (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Sym2 V → ℝ) (a : ℝ) : ℝ := if 0 < wedgeAt G z a then 1 else 0

noncomputable def supportProbability (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Sym2 V → ℝ) : ℝ := Threshold.average (supportAt G z)

theorem wedgeAt_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) (a : ℝ) :
    0 ≤ wedgeAt G z a := by
  unfold wedgeAt
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro v _
  apply sum_nonneg
  intro w _
  apply sum_nonneg
  intro x _
  unfold priceWedge Threshold.wedge
  split <;> (try split) <;> norm_num

private theorem measurable_wedgeAt (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) :
    Measurable (wedgeAt G z) := by
  unfold wedgeAt
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro v _
  apply Finset.measurable_sum
  intro w _
  apply Finset.measurable_sum
  intro x _
  unfold priceWedge
  split
  · unfold Threshold.wedge
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_le measurable_const (measurable_const.sub (measurable_const.mul measurable_id))))
  · exact measurable_const

private theorem support_integrable (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) :
    Integrable (supportAt G z) Threshold.law := by
  have he : supportAt G z = ({a | 0 < wedgeAt G z a} : Set ℝ).indicator (fun _ => (1 : ℝ)) := by
    funext a
    simp [supportAt, Set.indicator_apply]
  rw [he]
  exact (integrable_const _).indicator (measurableSet_lt measurable_const (measurable_wedgeAt G z))

theorem supportProbability_eq_measure (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) :
    supportProbability G z = 3 * Threshold.law.real {a | 0 < wedgeAt G z a} := by
  unfold supportProbability Threshold.average
  rw [show supportAt G z = ({a | 0 < wedgeAt G z a} : Set ℝ).indicator (fun _ => (1 : ℝ)) by
    funext a; simp [supportAt, Set.indicator_apply],
    integral_indicator_const _ (measurableSet_lt measurable_const (measurable_wedgeAt G z))]
  simp

/-- Exact membership in the union of the conflict intervals, with the
endpoint convention of the averaging measure. -/
theorem wedge_positive_iff_interval (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Sym2 V → ℝ) (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) (1/3)) :
    0 < wedgeAt G z a ↔ ∃ v w x, G.Adj v w ∧ G.Adj v x ∧ G.Adj w x ∧
      a ∈ Set.Ioc (max (z s(v,w)) (z s(v,x)))
        (min (1/3) ((1-z s(w,x))/2)) := by
  classical
  have hp (v w x : V) : 0 ≤ priceWedge G z v w x a := by
    unfold priceWedge Threshold.wedge
    split <;> (try split) <;> norm_num
  have hin (v w x : V) :
      0 < priceWedge G z v w x a ↔ G.Adj v w ∧ G.Adj v x ∧ G.Adj w x ∧
        a ∈ Set.Ioc (max (z s(v,w)) (z s(v,x))) (min (1/3) ((1-z s(w,x))/2)) := by
    have he : z s(w,x) ≤ 1-2*a ↔ a ≤ (1-z s(w,x))/2 :=
      ⟨fun h => by linarith,fun h => by linarith⟩
    unfold priceWedge Threshold.wedge
    by_cases h : G.Adj v w ∧ G.Adj v x ∧ G.Adj w x
    · simp only [h, ite_true, Set.mem_Ioc, max_lt_iff, le_min_iff, he, ha.2, true_and, and_assoc]
      split <;> simp_all
    · rw [if_neg h]
      exact ⟨fun hh => (lt_irrefl 0 hh).elim,
        fun hh => (h ⟨hh.1,hh.2.1,hh.2.2.1⟩).elim⟩
  constructor
  · intro h
    by_contra! hn
    have hz : (∑ v, ∑ w, ∑ x, priceWedge G z v w x a) = 0 := by
      apply sum_eq_zero
      intro v _
      apply sum_eq_zero
      intro w _
      apply sum_eq_zero
      intro x _
      refine le_antisymm (le_of_not_gt (fun hh => ?_)) (hp v w x)
      obtain ⟨h₁,h₂,h₃,hi⟩ := (hin v w x).1 hh
      exact hn v w x h₁ h₂ h₃ hi
    unfold wedgeAt at h
    rw [hz, zero_div] at h
    exact (lt_irrefl 0) h
  · rintro ⟨v,w,x,hh⟩
    have h₁ : 0 < priceWedge G z v w x a := (hin v w x).2 hh
    have h₂ : priceWedge G z v w x a ≤ ∑ i, priceWedge G z v w i a :=
      single_le_sum (f := fun i => priceWedge G z v w i a) (fun i _ => hp v w i) (mem_univ x)
    have h₃ : (∑ i, priceWedge G z v w i a) ≤ ∑ j, ∑ i, priceWedge G z v j i a :=
      single_le_sum (f := fun j => ∑ i, priceWedge G z v j i a)
        (fun j _ => sum_nonneg fun i _ => hp v j i) (mem_univ w)
    have h₄ : (∑ j, ∑ i, priceWedge G z v j i a) ≤ ∑ l, ∑ j, ∑ i, priceWedge G z l j i a :=
      single_le_sum (f := fun l => ∑ j, ∑ i, priceWedge G z l j i a)
        (fun l _ => sum_nonneg fun j _ => sum_nonneg fun i _ => hp l j i) (mem_univ v)
    unfold wedgeAt
    exact div_pos (h₁.trans_le (h₂.trans (h₃.trans h₄))) (by norm_num)

noncomputable def priceCutBase (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)^2/4 - G.edgeFinset.card +
  3*(∑ e ∈ G.edgeFinset, z e) - (∑ e ∈ G.edgeFinset, max (3*z e-1) 0)/2

/-- One minimum cut works for every integer threshold. This allows adjacent
thresholds to be interpolated after averaging over prices. -/
theorem exists_cut_support_ledger (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Sym2 V → ℝ) (hz : ∀ e ∈ G.edgeFinset, z e ∈ Set.Icc (0 : ℝ) 1) :
    ∃ cut : V → Bool, ∀ k : ℕ,
      (Nat.card (internalGraph G cut).edgeSet : ℝ) ≤ priceCutBase G z +
        supportProbability G z*(RobustNorinSunDensity.cutConstant*Fintype.card V)*k +
        Threshold.average (wedgeAt G z)/((k : ℝ)+1) := by
  classical
  let n : ℝ := Fintype.card V
  let A := RobustNorinSunDensity.cutConstant*n
  let d := deletionAt G z
  let m := marksAt G z
  let q := wedgeAt G z
  let p := supportAt G z
  let b (c : V → Bool) : ℝ := Nat.card (internalGraph G c).edgeSet
  obtain ⟨cut, _, hcut⟩ := exists_min_image (univ : Finset (V → Bool)) b ⟨fun _ => false, mem_univ _⟩
  have id : Integrable d Threshold.law :=
    integrable_finsetSum _ (fun e _ => Threshold.integrable_deleted (z e))
  have im : Integrable m Threshold.law :=
    integrable_finsetSum _ (fun e _ => Threshold.integrable_marked (z e))
  have iq : Integrable q Threshold.law := threshold_wedge_integrable G z
  have ip : Integrable p Threshold.law := support_integrable G z
  have ic (v : ℝ) : Integrable (fun _ : ℝ => v) Threshold.law := integrable_const _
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
  refine ⟨cut, fun k => ?_⟩
  let f₁ (a : ℝ) := n^2/4 + d a
  let f₂ (a : ℝ) := f₁ a - m a
  let f₃ (a : ℝ) := f₂ a + (A*k)*p a
  have h₁ : Integrable f₁ Threshold.law := (ic _).add id
  have h₂ : Integrable f₂ Threshold.law := h₁.sub im
  have h₃ : Integrable f₃ Threshold.law := h₂.add (ip.const_mul _)
  have hpoint (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) (1/3)) :
      b cut ≤ f₃ a + ((k : ℝ)+1)⁻¹*q a := by
    let H := keepGraph G z a
    let T := markGraph G z a
    letI : DecidableRel H.Adj := Classical.decRel _
    letI : DecidableRel T.Adj := Classical.decRel _
    have hTH : T ≤ H := fun x y hxy => ⟨hxy.1, by linarith only [hxy.2, ha.2]⟩
    have hsel (l : ℕ) :
        b cut ≤ n^2/4 + d a - m a + A*l + q a/((l : ℝ)+1) := by
      obtain ⟨c, hc⟩ := exists_cut_integer_threshold H T hTH l
      rw [mark_count G z a, threshold_conflicts G z a] at hc
      have hd := restore_deleted_cost G z a c
      have hmin := hcut c (mem_univ _)
      change b c ≤ (Nat.card (internalGraph H c).edgeSet : ℝ) + d a at hd
      change m a + (Nat.card (internalGraph H c).edgeSet : ℝ) ≤ n^2/4 + A*l + q a/((l : ℝ)+1) at hc
      linarith only [hc, hd, hmin]
    by_cases hq : 0 < q a
    · have hh := hsel k
      have hp' : p a = 1 := by simp [p, supportAt, show 0 < wedgeAt G z a from hq]
      simpa only [f₃,f₂,f₁,hp',mul_one,div_eq_mul_inv,mul_comm (q a)] using hh
    · have hq' : q a = 0 := le_antisymm (le_of_not_gt hq) (wedgeAt_nonneg G z a)
      have hh := hsel 0
      have hp' : p a = 0 := by simp [p,supportAt,show wedgeAt G z a = 0 from hq']
      simpa [f₃,f₂,f₁,hq',hp'] using (show b cut ≤ f₂ a by simpa [f₂,f₁,hq'] using hh)
  have hv := Threshold.average_mono (ic (b cut))
    (h₃.add (iq.const_mul (((k : ℝ)+1)⁻¹))) hpoint
  change Threshold.average (fun _ => b cut) ≤
    Threshold.average (fun a => f₃ a + ((k : ℝ)+1)⁻¹*q a) at hv
  rw [Threshold.average_const, Threshold.average_add h₃ (iq.const_mul _), Threshold.average_mul] at hv
  unfold f₃ at hv
  rw [Threshold.average_add h₂ (ip.const_mul _), Threshold.average_mul] at hv
  unfold f₂ at hv
  rw [Threshold.average_sub h₁ im] at hv
  unfold f₁ at hv
  rw [Threshold.average_add (ic _) id, Threshold.average_const, hD,hM] at hv
  unfold priceCutBase supportProbability
  dsimp only [n,A,p,q] at hv
  simpa only [div_eq_mul_inv] using (show b cut ≤ _ from by linarith only [hv])

/-- Support-sensitive correction for two consecutive integer thresholds. -/
theorem exists_cut_capped_support (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ)
    (hκ : 0 < κ) (z : Sym2 V → ℝ) (u : V → V → V → ℝ)
    (hz : ∀ e ∈ G.edgeFinset, z e ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ v w x, G.Adj v w → G.Adj v x → G.Adj w x →
      0 ≤ u v w x ∧ 1 ≤ z s(v,w) + z s(v,x) + z s(w,x) + u v w x)
    (j : ℕ) (hj : 0 < j) (hl : 1 ≤ ((j : ℝ)+1)*(2*κ/3))
    (hr : (j : ℝ)*(2*κ/3) ≤ 1) :
    ∃ cut : V → Bool, (Nat.card (internalGraph G cut).edgeSet : ℝ) ≤
      priceCutBase G z + 3*κ*dualSlack G u +
      supportProbability G z*(RobustNorinSunDensity.cutConstant*Fintype.card V)*
        (2*j - (2*κ/3)*j*((j : ℝ)+1)) := by
  classical
  obtain ⟨cut,hcut⟩ := exists_cut_support_ledger G z hz
  let F := (Nat.card (internalGraph G cut).edgeSet : ℝ)-priceCutBase G z
  let A := RobustNorinSunDensity.cutConstant*(Fintype.card V : ℝ)
  let p := supportProbability G z
  let q := Threshold.average (wedgeAt G z)
  let j' : ℝ := j
  have hj' : 0 < j' := by dsimp only [j']; exact_mod_cast hj
  have hh : (((j-1 : ℕ) : ℝ)) = j'-1 := by
    dsimp only [j']
    rw [Nat.cast_sub (Nat.succ_le_of_lt hj), Nat.cast_one]
  have hb₁ : F ≤ p*A*(j'-1) + q/j' := by
    have h := hcut (j-1)
    rw [hh, show j'-1+1=j' by ring] at h
    change _ ≤ priceCutBase G z + p*A*(j'-1) + q/j' at h
    unfold F
    linarith only [h]
  have hb₂ : F ≤ p*A*j' + q/(j'+1) := by
    have h := hcut j
    change _ ≤ priceCutBase G z + p*A*j' + q/(j'+1) at h
    unfold F
    linarith only [h]
  have ha₁ : j'*F ≤ p*A*j'*(j'-1)+q := by
    have h := (le_div_iff₀ hj').1 (show F-p*A*(j'-1) ≤ q/j' by linarith only [hb₁])
    nlinarith only [h]
  have ha₂ : (j'+1)*F ≤ p*A*(j'+1)*j'+q := by
    have h := (le_div_iff₀ (show 0<j'+1 by linarith)).1
      (show F-p*A*j' ≤ q/(j'+1) by linarith only [hb₂])
    nlinarith only [h]
  have hI := RobustNorinSunOptimization.dual_integer_interpolation A F p q (2*κ/3) j'
    (by linarith only [hl]) (by linarith only [hr]) ha₁ ha₂
  have hq : q ≤ (9/2)*dualSlack G u := average_wedgeAt G z u (fun e he => (hz e he).1) hu
  have hU := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*κ/3)
  refine ⟨cut, ?_⟩
  change _ ≤ priceCutBase G z + 3*κ*dualSlack G u + p*A*(2*j'-(2*κ/3)*j'*(j'+1))
  unfold F at hI
  nlinarith only [hI,hU]

#print axioms exists_cut_capped_support
#print axioms wedge_positive_iff_interval


theorem supportProbability_le_min_price (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : Sym2 V → ℝ) (l : ℝ) (hl : 0 ≤ l) (hmin : ∀ e ∈ G.edgeFinset, l ≤ z e) :
    supportProbability G z ≤ max (1-3*l) 0 := by
  have hh := Threshold.average_mono (support_integrable G z) (Threshold.integrable_marked l) (by
    intro a ha
    by_cases hp : 0 < wedgeAt G z a
    · obtain ⟨v,w,x,hvw,_,_,hi⟩ := (wedge_positive_iff_interval G z a ha).1 hp
      have hl' : l < a := (hmin _ (SimpleGraph.mem_edgeFinset.mpr
        (show s(v,w) ∈ G.edgeSet from hvw))).trans_lt ((le_max_left _ _).trans_lt hi.1)
      simp [supportAt, Threshold.marked, hp, hl']
    · simp [supportAt, Threshold.marked, hp]
      split <;> norm_num)
  rw [Threshold.average_marked l hl] at hh
  unfold supportProbability
  by_cases h : l ≤ 1/3
  · have hp : 0 ≤ 1-3*l := by linarith
    rw [max_eq_right (show 3*l-1 ≤ 0 by linarith)] at hh
    simpa only [add_zero, max_eq_left hp] using hh
  · have hp : 1-3*l ≤ 0 := by linarith
    rw [max_eq_left (show 0 ≤ 3*l-1 by linarith)] at hh
    rw [max_eq_right hp]
    linarith only [hh]

/-- Choosing the lower integer adjacent to 1/ρ gives the manuscript's
explicit correction, with ρ = 2κ/3. -/
theorem exists_cut_capped_support_floor (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ)
    (hκ : 0 < κ) (hk : κ ≤ 1) (z : Sym2 V → ℝ) (u : V → V → V → ℝ)
    (hz : ∀ e ∈ G.edgeFinset, z e ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ v w x, G.Adj v w → G.Adj v x → G.Adj w x →
      0 ≤ u v w x ∧ 1 ≤ z s(v,w) + z s(v,x) + z s(w,x) + u v w x) :
    let ρ := 2*κ/3
    let j := ⌊ρ⁻¹⌋₊
    ∃ cut : V → Bool, (Nat.card (internalGraph G cut).edgeSet : ℝ) ≤
      priceCutBase G z + 3*κ*dualSlack G u +
      supportProbability G z*(RobustNorinSunDensity.cutConstant*Fintype.card V)*
        (2*j - ρ*j*((j : ℝ)+1)) := by
  dsimp only
  let ρ : ℝ := 2*κ/3
  let j : ℕ := ⌊ρ⁻¹⌋₊
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := by dsimp [ρ]; linarith
  have h₁ : 1 ≤ ρ⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hρ).2
    simpa using hρ₁
  have hj : 0 < j := by
    change 1 ≤ ⌊ρ⁻¹⌋₊
    exact (Nat.le_floor_iff (inv_nonneg.mpr hρ.le)).2 (by simpa using h₁)
  have hl : 1 ≤ ((j : ℝ)+1)*ρ := by
    have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (ρ⁻¹)).le hρ.le
    rwa [inv_mul_cancel₀ hρ.ne'] at h
  have hr : (j : ℝ)*ρ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hρ.le)) hρ.le
    rwa [inv_mul_cancel₀ hρ.ne'] at h
  exact exists_cut_capped_support G κ hκ z u hz hu j hj hl hr

#print axioms exists_cut_capped_support_floor
#print axioms supportProbability_le_min_price


/-- In the constant-price example the positive-conflict event is the same
interval for every triangle, so its probability is exactly 1/25. -/
theorem supportProbability_const_example (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTri : ∃ v w x, G.Adj v w ∧ G.Adj v x ∧ G.Adj w x) :
    supportProbability G (fun _ => 8/25) = 1/25 := by
  unfold supportProbability
  have he : Threshold.average (supportAt G (fun _ => 8/25)) =
      Threshold.average (Threshold.event (8/25) (1/3)) := by
    apply Threshold.average_congr
    intro a ha
    have hw := wedge_positive_iff_interval G (fun _ => 8/25) a ha
    have hupper : min (1/3 : ℝ) ((1-(8/25 : ℝ))/2) = 1/3 :=
      min_eq_left (by norm_num)
    have hp : 0 < wedgeAt G (fun _ => 8/25) a ↔ a ∈ Set.Ioc (8/25 : ℝ) (1/3) := by
      rw [hw]
      simp only [max_self,hupper]
      constructor
      · rintro ⟨v,w,x,_,_,_,h⟩
        exact h
      · intro h
        obtain ⟨v,w,x,h₁,h₂,h₃⟩ := hTri
        exact ⟨v,w,x,h₁,h₂,h₃,h⟩
    simp only [supportAt,Threshold.event,Set.indicator_apply,hp]
  rw [he,Threshold.average_event (8/25) (1/3) (by norm_num) le_rfl]
  norm_num

#print axioms supportProbability_const_example

end RobustNorinSun





