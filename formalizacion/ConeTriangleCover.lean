module

public import ConeRatio

@[expose] public section

open Finset
open scoped Sym2

namespace RobustNorinSun

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every triangle contains at least j selected edges. Allowing pairs outside
the edge set leaves the minimum unchanged, by restriction to graph edges. -/
def TriangleMulticover (G : SimpleGraph V) (j : ℕ) (F : Finset (Sym2 V)) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
    j ≤ (if s(a,b) ∈ F then 1 else 0) + (if s(a,c) ∈ F then 1 else 0) +
      (if s(b,c) ∈ F then 1 else 0)

noncomputable def triangleTau (G : SimpleGraph V) (j : ℕ) : ℕ :=
  sInf {m | ∃ F, TriangleMulticover G j F ∧ m = F.card}

private def spoke (v : V) : Sym2 (Option V) := s(none, some v)
private def liftBase : Sym2 V → Sym2 (Option V) := Sym2.map some

omit [Fintype V] [DecidableEq V] in
private theorem spoke_inj : Function.Injective (spoke (V := V)) := by
  intro v w h
  simpa [spoke, Sym2.mk_eq_mk_iff] using h

omit [Fintype V] [DecidableEq V] in
private theorem liftBase_inj : Function.Injective (liftBase (V := V)) :=
  Sym2.map.injective (Option.some_injective V)

omit [Fintype V] [DecidableEq V] in
private theorem spoke_ne_liftBase (v : V) (e : Sym2 V) : spoke v ≠ liftBase e := by
  induction e using Sym2.inductionOn with
  | _ a b => simp [spoke, liftBase]

private def joinCover (U : Finset V) (F : Finset (Sym2 V)) : Finset (Sym2 (Option V)) :=
  U.image spoke ∪ F.image liftBase

private theorem card_joinCover (U : Finset V) (F : Finset (Sym2 V)) :
    (joinCover U F).card = U.card + F.card := by
  have hd : Disjoint (U.image spoke) (F.image liftBase) := by
    refine Finset.disjoint_left.mpr ?_
    intro e hU hF
    obtain ⟨v, _, rfl⟩ := mem_image.mp hU
    obtain ⟨f, _, hf⟩ := mem_image.mp hF
    exact spoke_ne_liftBase v f hf.symm
  rw [joinCover, card_union_of_disjoint hd, card_image_of_injective _ spoke_inj,
    card_image_of_injective _ liftBase_inj]

private theorem mem_spoke_join (U : Finset V) (F : Finset (Sym2 V)) (v : V) :
    spoke v ∈ joinCover U F ↔ v ∈ U := by
  simp only [joinCover, mem_union, mem_image]
  constructor
  · rintro (⟨w, hw, e⟩ | ⟨f, _, e⟩)
    · rwa [spoke_inj e] at hw
    · exact (spoke_ne_liftBase v f e.symm).elim
  · exact fun hv => Or.inl ⟨v, hv, rfl⟩

private theorem mem_base_join (U : Finset V) (F : Finset (Sym2 V)) (e : Sym2 V) :
    liftBase e ∈ joinCover U F ↔ e ∈ F := by
  simp only [joinCover, mem_union, mem_image]
  constructor
  · rintro (⟨v, _, h⟩ | ⟨f, hf, h⟩)
    · exact (spoke_ne_liftBase v e h).elim
    · rwa [liftBase_inj h] at hf
  · exact fun hf => Or.inr ⟨e, hf, rfl⟩

private theorem mem_mk_spoke (U : Finset V) (F : Finset (Sym2 V)) (v : V) :
    s(none, some v) ∈ joinCover U F ↔ v ∈ U :=
  mem_spoke_join U F v

private theorem mem_mk_base (U : Finset V) (F : Finset (Sym2 V)) (v w : V) :
    s(some v, some w) ∈ joinCover U F ↔ s(v,w) ∈ F :=
  mem_base_join U F s(v,w)

private theorem joinCover_is_cover {G : SimpleGraph V} {j : ℕ}
    {U : Finset V} {F : Finset (Sym2 V)} (h : ConeCover G j U F)
    (hFree : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False) :
    TriangleMulticover (coneGraph G) j (joinCover U F) := by
  intro a b c hab hac hbc
  cases a <;> cases b <;> cases c <;> simp [coneGraph] at hab hac hbc
  · rename_i v w
    simpa only [mem_mk_spoke, mem_mk_base] using h v w hbc
  · rename_i v w
    rw [Sym2.eq_swap (a := some v) (b := none)]
    simp only [mem_mk_spoke, mem_mk_base]
    have := h v w hac
    omega
  · rename_i v w
    rw [Sym2.eq_swap (a := some v) (b := none), Sym2.eq_swap (a := some w) (b := none)]
    simp only [mem_mk_spoke, mem_mk_base]
    have := h v w hab
    omega
  · exact (hFree _ _ _ hab hac hbc).elim

private theorem splitCover (G : SimpleGraph V) (j : ℕ) (K : Finset (Sym2 (Option V)))
    (h : TriangleMulticover (coneGraph G) j K) :
    ∃ U F, ConeCover G j U F ∧ U.card + F.card ≤ K.card := by
  classical
  let U := (univ : Finset V).filter (fun v => spoke v ∈ K)
  let F := (univ : Finset (Sym2 V)).filter (fun e => liftBase e ∈ K)
  refine ⟨U, F, ?_, ?_⟩
  · intro v w hvw
    have hc := h none (some v) (some w) (by simp [coneGraph]) (by simp [coneGraph]) hvw
    have hU (x : V) : x ∈ U ↔ spoke x ∈ K := by
      exact mem_filter.trans (by simp only [mem_univ, true_and])
    have hF (e : Sym2 V) : e ∈ F ↔ liftBase e ∈ K := by
      exact mem_filter.trans (by simp only [mem_univ, true_and])
    simp only [hU, hF]
    exact hc
  · rw [← card_joinCover U F]
    apply card_le_card
    intro e he
    rcases mem_union.mp he with hU | hF
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hU
      exact (mem_filter.mp hv).2
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp hF
      exact (mem_filter.mp hf).2

theorem triangleTau_cone_eq (G : SimpleGraph V) (j : ℕ) (hj : j ≤ 2)
    (hFree : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False) :
    triangleTau (coneGraph G) j = coneTau G j := by
  classical
  have hAll : ConeCover G j univ ∅ := by intro v w _; simpa using hj
  have h₁ : ( {m | ∃ (F : Finset (Sym2 (Option V))),
      TriangleMulticover (coneGraph G) j F ∧ m = F.card} : Set ℕ).Nonempty :=
    ⟨_, _, joinCover_is_cover hAll hFree, rfl⟩
  have h₂ : ({m | ∃ U F, ConeCover G j U F ∧ m = U.card + F.card} : Set ℕ).Nonempty :=
    ⟨_, univ, ∅, hAll, rfl⟩
  unfold triangleTau coneTau
  apply le_antisymm
  · apply le_csInf h₂
    rintro m ⟨U, F, h, rfl⟩
    exact csInf_le (OrderBot.bddBelow _) ⟨joinCover U F, joinCover_is_cover h hFree, (card_joinCover U F).symm⟩
  · apply le_csInf h₁
    rintro m ⟨K, h, rfl⟩
    obtain ⟨U, F, hUF, hcard⟩ := splitCover G j K h
    have hm : U.card + F.card ∈ {m | ∃ U F, ConeCover G j U F ∧ m = U.card + F.card} :=
      ⟨U, F, hUF, rfl⟩
    exact (csInf_le (OrderBot.bddBelow _) hm).trans hcard

theorem triangleTau_one_le_two (G : SimpleGraph V) :
    triangleTau G 1 ≤ triangleTau G 2 := by
  classical
  have hc : TriangleMulticover G 2 univ := by
    intro a b c hab hac hbc
    simp
  unfold triangleTau
  have hne : ({m | ∃ F : Finset (Sym2 V), TriangleMulticover G 2 F ∧ m = F.card} :
      Set ℕ).Nonempty := ⟨_, univ, hc, rfl⟩
  apply le_csInf hne
  rintro m ⟨F, hF, rfl⟩
  exact csInf_le (OrderBot.bddBelow _) ⟨F, fun a b c hab hac hbc =>
    (by decide : 1 ≤ 2).trans (hF a b c hab hac hbc), rfl⟩

theorem independentCount_le_card (G : SimpleGraph V) :
    independentCount G ≤ Fintype.card V := by
  classical
  unfold independentCount
  exact Finset.sup_le (fun s _ => Finset.card_le_univ s)

theorem triangleTau_eq_on_edges (G : SimpleGraph V) (j : ℕ) (hj : j ≤ 3) :
    triangleTau G j =
      sInf {m | ∃ F : Finset (Sym2 V), TriangleMulticover G j F ∧
        (∀ e ∈ F, e ∈ G.edgeSet) ∧ m = F.card} := by
  classical
  let R (F : Finset (Sym2 V)) := F.filter (fun e => e ∈ G.edgeSet)
  have hR (F : Finset (Sym2 V)) (hF : TriangleMulticover G j F) :
      TriangleMulticover G j (R F) := by
    intro a b c hab hac hbc
    simpa [R, hab, hac, hbc] using hF a b c hab hac hbc
  have hEdges (F : Finset (Sym2 V)) : ∀ e ∈ R F, e ∈ G.edgeSet :=
    fun e he => (mem_filter.mp he).2
  have hAll : TriangleMulticover G j univ := by
    intro a b c hab hac hbc
    simpa using hj
  unfold triangleTau
  apply le_antisymm
  · have hne : ({m | ∃ F : Finset (Sym2 V), TriangleMulticover G j F ∧
        (∀ e ∈ F, e ∈ G.edgeSet) ∧ m = F.card} : Set ℕ).Nonempty :=
      ⟨_, R univ, hR univ hAll, hEdges univ, rfl⟩
    apply le_csInf hne
    rintro m ⟨F, hF, _, rfl⟩
    exact csInf_le (OrderBot.bddBelow _) ⟨F, hF, rfl⟩
  · have hne : ({m | ∃ F : Finset (Sym2 V), TriangleMulticover G j F ∧
        m = F.card} : Set ℕ).Nonempty := ⟨_, univ, hAll, rfl⟩
    apply le_csInf hne
    rintro m ⟨F, hF, rfl⟩
    have hm : (R F).card ∈ {m | ∃ F : Finset (Sym2 V),
        TriangleMulticover G j F ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧ m = F.card} :=
      ⟨R F, hR F hF, hEdges F, rfl⟩
    exact (csInf_le (OrderBot.bddBelow _) hm).trans
      (card_le_card (filter_subset _ _))

#print axioms triangleTau_cone_eq
#print axioms triangleTau_eq_on_edges

end RobustNorinSun
