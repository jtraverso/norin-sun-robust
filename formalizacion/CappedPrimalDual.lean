module

public import TriangleIncidence
public import ThresholdSupport
public import FiniteLPDuality

@[expose] public section

open Finset Set
open scoped Sym2

namespace RobustNorinSun

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev PhysicalEdge (G : SimpleGraph V) [DecidableRel G.Adj] := {e // e ∈ G.edgeFinset}

noncomputable def incidence (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : PhysicalEdge G) (t : Triangle G) : ℝ := if e.1 ∈ trianglePairs t.1 then 1 else 0

noncomputable def edgePriceSum (z : Sym2 V → ℝ) (t : Finset V) : ℝ :=
  ∑ e ∈ trianglePairs t, z e

theorem edgePriceSum_triple (z : Sym2 V → ℝ) {a b c : V}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    edgePriceSum z {a,b,c} = z s(a,b)+z s(a,c)+z s(b,c) := by
  classical
  unfold edgePriceSum
  rw [trianglePairs_triple hab hac hbc]
  have h₁ : s(a,b) ≠ s(a,c) := by simp [hbc,hac]
  have h₂ : s(a,b) ≠ s(b,c) := by simp [hab,hbc,hac]
  have h₃ : s(a,c) ≠ s(b,c) := by simp [hab,hac]
  simp [sum_insert,h₁,h₂,h₃,add_assoc]

private def extendEdge (G : SimpleGraph V) [DecidableRel G.Adj] (x : PhysicalEdge G → ℝ) (e : Sym2 V) : ℝ :=
  if h : e ∈ G.edgeFinset then x ⟨e,h⟩ else 0

private def extendTriangle (G : SimpleGraph V) [DecidableRel G.Adj] (x : Triangle G → ℝ)
    (t : Finset V) : ℝ :=
  if h : t ∈ G.cliqueFinset 3 then x ⟨t,h⟩ else 0

private theorem sum_physical_edges (G : SimpleGraph V) [DecidableRel G.Adj] (x : PhysicalEdge G → ℝ) :
    (∑ e : PhysicalEdge G, x e) = ∑ e ∈ G.edgeFinset, extendEdge G x e := by
  rw [Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro e _
  simp [extendEdge]

private theorem sum_physical_triangles (G : SimpleGraph V) [DecidableRel G.Adj] (x : Triangle G → ℝ) :
    (∑ t : Triangle G, x t) = ∑ t ∈ G.cliqueFinset 3, extendTriangle G x t := by
  rw [Finset.sum_subtype (G.cliqueFinset 3) (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro t _
  simp [extendTriangle]

private theorem sum_incidence_prices (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : PhysicalEdge G → ℝ) (t : Triangle G) :
    (∑ e : PhysicalEdge G, incidence G e t * x e) = edgePriceSum (extendEdge G x) t.1 := by
  classical
  have he (e : PhysicalEdge G) : incidence G e t*x e =
      if e.1 ∈ trianglePairs t.1 then extendEdge G x e.1 else 0 := by
    unfold incidence
    split <;> simp [*,extendEdge,e.2]
  simp only [he]
  let f (e : Sym2 V) : ℝ := if e ∈ trianglePairs t.1 then extendEdge G x e else 0
  calc
    _ = ∑ e ∈ G.edgeFinset, f e := (Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl) f).symm
    _ = _ := by
      unfold f edgePriceSum
      rw [← sum_filter]
      congr 1
      ext e
      exact ⟨fun h => (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨trianglePairs_subset G t h,h⟩⟩

private theorem slack_of_triangles (G : SimpleGraph V) [DecidableRel G.Adj] (x : Triangle G → ℝ) :
    dualSlack G (fun v w y => extendTriangle G x {v,w,y}) = ∑ t : Triangle G, x t := by
  unfold dualSlack
  rw [sum_ordered_triangle_support, sum_physical_triangles]
  ring

private theorem primal_cost_to_dual (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ)
    (hκ : 0 ≤ κ) (x : PhysicalEdge G → ℝ) (u : Triangle G → ℝ)
    (hx : ∀ e, 0 ≤ x e) (hu : ∀ t, 0 ≤ u t)
    (hcover : ∀ t, 1 ≤ (∑ e, incidence G e t*x e) + u t) :
    cappedDualValue G κ ≤ (∑ e, x e) + κ*(∑ t, u t) := by
  rw [sum_physical_edges, ← slack_of_triangles]
  apply cappedDualValue_le_feasible G κ hκ (extendEdge G x) _ (fun e he => by
    simpa [extendEdge,he] using hx ⟨e,he⟩)
  intro v w y hvw hvy hwy
  let t : Triangle G := ⟨{v,w,y}, G.mem_cliqueFinset_iff.2 (G.is3Clique_triple_iff.2 ⟨hvw,hvy,hwy⟩)⟩
  have hh := hcover t
  rw [sum_incidence_prices] at hh
  change 1 ≤ edgePriceSum (extendEdge G x) {v,w,y} + u t at hh
  rw [edgePriceSum_triple _ hvw.ne hvy.ne hwy.ne] at hh
  rw [extendTriangle, dif_pos (show {v,w,y} ∈ G.cliqueFinset 3 from t.2)]
  exact ⟨hu t,hh⟩

private theorem leastSlack_physical (G : SimpleGraph V) [DecidableRel G.Adj] (z : Sym2 V → ℝ) :
    dualSlack G (leastSlack z) = ∑ t : Triangle G, max (1-edgePriceSum z t.1) 0 := by
  classical
  unfold dualSlack
  have hh (v w y : V) :
      (if G.Adj v w ∧ G.Adj v y ∧ G.Adj w y then leastSlack z v w y else 0) =
      (if G.Adj v w ∧ G.Adj v y ∧ G.Adj w y then
        extendTriangle G (fun t => max (1-edgePriceSum z t.1) 0) {v,w,y} else 0) := by
    split
    next h =>
      have ht : {v,w,y} ∈ G.cliqueFinset 3 :=
        G.mem_cliqueFinset_iff.2 (G.is3Clique_triple_iff.2 h)
      rw [extendTriangle, dif_pos ht, edgePriceSum_triple _ h.1.ne h.2.1.ne h.2.2.ne]
      rfl
    next h => simp [h]
  simp only [hh]
  exact slack_of_triangles G _

/-- The primal has one variable per physical triangle and one constraint per
physical edge, plus the cap on each triangle variable. -/
def IsCappedPacking (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ)
    (w : Triangle G → ℝ) : Prop :=
  (∀ t, 0 ≤ w t ∧ w t ≤ κ) ∧ ∀ e : PhysicalEdge G, (∑ t, incidence G e t*w t) ≤ 1

noncomputable def cappedPrimalValue (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ w, IsCappedPacking G κ w ∧ v = ∑ t, w t}

theorem capped_primal_attains_dual (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ w : Triangle G → ℝ, IsCappedPacking G κ w ∧ (∑ t, w t) = cappedDualValue G κ := by
  classical
  let E := PhysicalEdge G
  let T := Triangle G
  let A : (E ⊕ T) → T → ℝ := Sum.elim (incidence G) (fun a b => if a = b then 1 else 0)
  let r : (E ⊕ T) → ℝ := Sum.elim (fun _ => 1) (fun _ => κ)
  have hA (e : E ⊕ T) (t : T) : 0 ≤ A e t := by
    cases e <;> simp only [A, Sum.elim_inl, Sum.elim_inr, incidence] <;> split <;> norm_num
  have hr (e : E ⊕ T) : 0 ≤ r e := by cases e <;> simp [r,hκ]
  have hcol (t : T) : ∃ e, 0 < A e t := ⟨Sum.inr t, by simp [A]⟩
  let D : Set ℝ := {v | ∃ x : E ⊕ T → ℝ, (∀ e, 0 ≤ x e) ∧
    (∀ t, 1 ≤ ∑ e, A e t * x e) ∧ v = ∑ e, r e*x e}
  obtain ⟨w,hw,hcap,hobj⟩ := FiniteLP.covering_packing_duality A r hA hr hcol
  change (∑ t, w t) = sInf D at hobj
  have hsums (x : E ⊕ T → ℝ) (t : T) : (∑ e, A e t*x e) =
      (∑ e : E, incidence G e t*x (Sum.inl e)) + x (Sum.inr t) := by
    rw [Fintype.sum_sum_type]
    simp [A, ite_mul]
    rw [sum_eq_single t]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hcost (x : E ⊕ T → ℝ) : (∑ e, r e*x e) =
      (∑ e : E, x (Sum.inl e)) + κ*(∑ t : T, x (Sum.inr t)) := by
    rw [Fintype.sum_sum_type, mul_sum]
    simp [r]
  have hbound : ∀ v ∈ D, cappedDualValue G κ ≤ v := by
    rintro v ⟨x,hx,hcov,rfl⟩
    rw [hcost]
    exact primal_cost_to_dual G κ hκ (fun e => x (Sum.inl e)) (fun t => x (Sum.inr t))
      (fun e => hx _) (fun t => hx _) (fun t => by rw [← hsums x t]; exact hcov t)
  obtain ⟨z,hz,hzmin⟩ := cappedDualValue_attained G κ
  let x : E ⊕ T → ℝ := Sum.elim (fun e => z e.1) (fun t => max (1-edgePriceSum z t.1) 0)
  have hzD : cappedDualValue G κ ∈ D := by
    refine ⟨x, ?_, ?_, ?_⟩
    · intro e
      cases e
      next e => exact hz.1 e.1
      next t => exact le_max_right _ _
    · intro t
      rw [hsums]
      change 1 ≤ (∑ e : E, incidence G e t*z e.1) + max (1-edgePriceSum z t.1) 0
      have he : extendEdge G (fun e => z e.1) = fun e => if e ∈ G.edgeFinset then z e else 0 := by
        funext e
        simp [extendEdge]
      rw [sum_incidence_prices, he]
      have heSum : edgePriceSum (fun e => if e ∈ G.edgeFinset then z e else 0) t.1 =
          edgePriceSum z t.1 := by
        unfold edgePriceSum
        exact sum_congr rfl (fun e he => if_pos (trianglePairs_subset G t he))
      rw [heSum]
      linarith only [le_max_left (1-edgePriceSum z t.1) (0:ℝ)]
    · rw [← hzmin, hcost]
      unfold cappedPriceObjective
      rw [leastSlack_physical]
      congr 1
      exact Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl) z
  refine ⟨w, ⟨fun t => ⟨hw t,?_⟩,fun e => ?_⟩, ?_⟩
  · have h := hcap (Sum.inr t)
    simp only [A,r,Sum.elim_inr,ite_mul,one_mul,zero_mul] at h
    rw [sum_eq_single t] at h
    · simpa using h
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · exact hcap (Sum.inl e)
  · rw [hobj]
    exact le_antisymm (csInf_le ⟨_,hbound⟩ hzD) (le_csInf ⟨_,hzD⟩ hbound)

theorem capped_primal_eq_dual (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : ℝ) (hκ : 0 ≤ κ) : cappedPrimalValue G κ = cappedDualValue G κ := by
  classical
  obtain ⟨w,hw,hm⟩ := capped_primal_attains_dual G κ hκ
  apply IsGreatest.csSup_eq
  refine ⟨⟨w,hw,hm.symm⟩,?_⟩
  rintro v ⟨p,hp,rfl⟩
  obtain ⟨z,hz,hopt⟩ := cappedDualValue_attained G κ
  let u (t : Triangle G) : ℝ := max (1-edgePriceSum z t.1) 0
  rw [← hopt]
  calc
    _ ≤ ∑ t : Triangle G, (edgePriceSum z t.1 + u t)*p t := by
      apply sum_le_sum
      intro t _
      have hh : 1 ≤ edgePriceSum z t.1 + u t := by
        dsimp [u]
        linarith only [le_max_left (1-edgePriceSum z t.1) (0:ℝ)]
      simpa using mul_le_mul_of_nonneg_right hh (hp.1 t).1
    _ ≤ _ := by
      have hE (t : Triangle G) : edgePriceSum z t.1 = ∑ e : PhysicalEdge G, incidence G e t*z e.1 := by
        rw [sum_incidence_prices]
        unfold edgePriceSum
        exact sum_congr rfl (fun e he => by simp [extendEdge,trianglePairs_subset G t he])
      have hl : (∑ t : Triangle G, edgePriceSum z t.1*p t) ≤ ∑ e : PhysicalEdge G, z e.1 := by
        simp_rw [hE, sum_mul]
        rw [sum_comm]
        apply sum_le_sum
        intro e _
        calc
          _ = z e.1*(∑ t : Triangle G, incidence G e t*p t) := by
            rw [mul_sum]
            exact sum_congr rfl (fun _ _ => by ring)
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (hp.2 e) (hz.1 e.1)
      have hu : (∑ t : Triangle G, u t*p t) ≤ κ*∑ t : Triangle G, u t := by
        rw [mul_sum]
        exact sum_le_sum (fun t _ => by
          rw [mul_comm κ]
          exact mul_le_mul_of_nonneg_left (hp.1 t).2 (le_max_right _ _))
      unfold cappedPriceObjective
      rw [leastSlack_physical]
      have hsum : (∑ e : PhysicalEdge G, z e.1) = ∑ e ∈ G.edgeFinset, z e :=
        (Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl) z).symm
      rw [hsum] at hl
      simp only [add_mul,sum_add_distrib]
      exact add_le_add hl hu

#print axioms capped_primal_attains_dual
#print axioms capped_primal_eq_dual


/-- The support-sensitive price-cut bound in terms of the optimal mass of
the physical capped packing. -/
theorem exists_cut_capped_primal_support (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ : ℝ) (hκ : 0 < κ) (hk : κ ≤ 1) :
    let ρ := 2*κ/3
    let j := ⌊ρ⁻¹⌋₊
    ∃ z ∈ cappedPriceBox V, cappedPriceObjective G κ z = cappedPrimalValue G κ ∧
      ∃ cut : V → Bool, (Nat.card (internalGraph G cut).edgeSet : ℝ) ≤
        (Fintype.card V : ℝ)^2/4 - G.edgeFinset.card + 3*cappedPrimalValue G κ -
        (∑ e ∈ G.edgeFinset, max (3*z e-1) 0)/2 +
        supportProbability G z*(RobustNorinSunDensity.cutConstant*Fintype.card V)*
          (2*j - ρ*j*((j : ℝ)+1)) := by
  obtain ⟨z,hz,hmin⟩ := cappedDualValue_attained G κ
  have hval := capped_primal_eq_dual G κ hκ.le
  have hfeasible (v w x : V) : 0 ≤ leastSlack z v w x ∧
      1 ≤ z s(v,w) + z s(v,x) + z s(w,x) + leastSlack z v w x := by
    unfold leastSlack
    constructor
    · exact le_max_right _ _
    · linarith only [le_max_left (1-(z s(v,w)+z s(v,x)+z s(w,x))) (0 : ℝ)]
  obtain ⟨cut,hcut⟩ := exists_cut_capped_support_floor G κ hκ hk z (leastSlack z)
    (fun e _ => ⟨hz.1 e,hz.2 e⟩) (fun v w x _ _ _ => hfeasible v w x)
  have hbase : priceCutBase G z + 3*κ*dualSlack G (leastSlack z) =
      (Fintype.card V : ℝ)^2/4 - G.edgeFinset.card + 3*cappedPrimalValue G κ -
        (∑ e ∈ G.edgeFinset, max (3*z e-1) 0)/2 := by
    rw [hval,← hmin]
    unfold priceCutBase cappedPriceObjective
    ring
  refine ⟨z,hz,hmin.trans hval.symm,cut,?_⟩
  rwa [hbase] at hcut

#print axioms exists_cut_capped_primal_support

end RobustNorinSun





