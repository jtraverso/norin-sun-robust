module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

@[expose] public section

open Finset Filter
open scoped Sym2 Topology

namespace RobustNorinSun

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cone triangle is represented by a base edge and its two spokes.
If the base is triangle-free, these are all triangles of the cone. -/
def ConeCover (G : SimpleGraph V) (j : ℕ) (spokes : Finset V) (bases : Finset (Sym2 V)) : Prop :=
  ∀ v w, G.Adj v w →
    j ≤ (if v ∈ spokes then 1 else 0) + (if w ∈ spokes then 1 else 0) +
      (if s(v,w) ∈ bases then 1 else 0)

noncomputable def coneTau (G : SimpleGraph V) (j : ℕ) : ℕ :=
  sInf {b | ∃ spokes bases, ConeCover G j spokes bases ∧ b = spokes.card + bases.card}

noncomputable def independentCount (G : SimpleGraph V) : ℕ := by
  classical
  exact ((univ : Finset V).powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V))).sup card

private theorem independentCount_attained (G : SimpleGraph V) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = independentCount G := by
  classical
  let S := (univ : Finset V).powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V))
  have hne : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image S card hne
  refine ⟨I,(mem_filter.mp hI).2,?_⟩
  change I.card = S.sup card
  exact le_antisymm (Finset.le_sup hI) (Finset.sup_le fun J hJ => hmax J hJ)

private theorem independentCount_ge (G : SimpleGraph V) (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    I.card ≤ independentCount G := by
  classical
  unfold independentCount
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ I),hI⟩)

private noncomputable def endpoint (e : Sym2 V) : V :=
  Classical.choose (show ∃ x, x ∈ e by
    induction e using Sym2.inductionOn with
    | _ v w => exact ⟨v,Sym2.mem_mk_left _ _⟩)

private theorem endpoint_mem (e : Sym2 V) : endpoint e ∈ e :=
  Classical.choose_spec (show ∃ x, x ∈ e by
    induction e using Sym2.inductionOn with
    | _ v w => exact ⟨v,Sym2.mem_mk_left _ _⟩)

theorem coneTau_one (G : SimpleGraph V) :
    coneTau G 1 = Fintype.card V - independentCount G := by
  classical
  obtain ⟨I,hI,hIc⟩ := independentCount_attained G
  have hc : ConeCover G 1 (univ \ I) ∅ := by
    intro v w hvw
    by_cases hv : v ∈ I <;> by_cases hw : w ∈ I
    · exact (hI hv hw hvw.ne hvw).elim
    · simp [hv,hw]
    · simp [hv,hw]
    · simp [hv,hw]
  have hmem : Fintype.card V-independentCount G ∈
      {b | ∃ spokes bases, ConeCover G 1 spokes bases ∧ b=spokes.card+bases.card} := by
    refine ⟨univ \ I,∅,hc,?_⟩
    simp [card_sdiff_of_subset (subset_univ I),hIc]
  unfold coneTau
  apply IsLeast.csInf_eq
  refine ⟨hmem,?_⟩
  rintro b ⟨U,F,hUF,rfl⟩
  let C := U ∪ F.image endpoint
  have hCompl : G.IsIndepSet ((univ \ C : Finset V) : Set V) := by
    intro v hv w hw _ hvw
    have hvc := (Finset.mem_sdiff.mp hv).2
    have hwc := (Finset.mem_sdiff.mp hw).2
    have h₁ : v ∉ U := fun h => hvc (mem_union_left _ h)
    have h₂ : w ∉ U := fun h => hwc (mem_union_left _ h)
    have he : s(v,w) ∈ F := by
      by_contra hn
      simpa [h₁,h₂,hn] using hUF v w hvw
    have hC : endpoint s(v,w) ∈ C := mem_union_right _ (mem_image_of_mem endpoint he)
    have hE := endpoint_mem s(v,w)
    rcases Sym2.mem_iff.mp hE with h | h
    · exact hvc (h ▸ hC)
    · exact hwc (h ▸ hC)
  have hAlpha := independentCount_ge G _ hCompl
  have hcompl : (univ \ C : Finset V).card + C.card = Fintype.card V := by
    simpa using card_sdiff_add_card_eq_card (subset_univ C)
  have hC : C.card ≤ U.card+F.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  omega

theorem coneTau_two_bounds (G : SimpleGraph V) :
    coneTau G 1 ≤ coneTau G 2 ∧ coneTau G 2 ≤ Fintype.card V := by
  classical
  have hAll : ConeCover G 2 univ ∅ := by intro v w _; simp
  have hmem : Fintype.card V ∈
      {b | ∃ spokes bases, ConeCover G 2 spokes bases ∧ b=spokes.card+bases.card} :=
    ⟨univ,∅,hAll,by simp⟩
  constructor
  · unfold coneTau
    apply le_csInf ⟨_,hmem⟩
    rintro b ⟨U,F,hUF,rfl⟩
    exact csInf_le (OrderBot.bddBelow _) ⟨U,F,fun v w h => (by decide : 1≤2).trans (hUF v w h),rfl⟩
  · exact csInf_le (OrderBot.bddBelow _) hmem

/-- Squeeze argument for the cone family. The input supplies the external
Ramsey estimate α(Hₖ)/|Hₖ| → 0. -/
theorem cone_ratio_limit {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (G : ∀ k, SimpleGraph (V k)) (hn : ∀ k, 0 < Fintype.card (V k))
    (hα : Tendsto (fun k => (independentCount (G k) : ℝ)/Fintype.card (V k)) atTop (𝓝 0)) :
    Tendsto (fun k => (coneTau (G k) 2 : ℝ)/coneTau (G k) 1) atTop (𝓝 1) := by
  classical
  let n (k : ℕ) : ℝ := Fintype.card (V k)
  let a (k : ℕ) : ℝ := independentCount (G k)
  let L (k : ℕ) : ℝ := coneTau (G k) 1
  let U (k : ℕ) : ℝ := coneTau (G k) 2
  have hn' (k : ℕ) : 0 < n k := by dsimp only [n]; exact_mod_cast hn k
  have he (k : ℕ) : L k = n k-a k := by
    unfold L n a
    rw [coneTau_one, Nat.cast_sub]
    obtain ⟨I,_,hI⟩ := independentCount_attained (G k)
    rw [← hI, ← card_univ]
    exact card_le_card (subset_univ _)
  have hlim : Tendsto (fun k => 1/(1-a k/n k)) atTop (𝓝 1) := by
    have ha : Tendsto (fun k => a k/n k) atTop (𝓝 0) := hα
    have hd : Tendsto (fun k => 1-a k/n k) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ha
    simpa only [one_div, inv_one] using hd.inv₀ one_ne_zero
  have hpos : ∀ᶠ k in atTop, a k/n k < 1 := hα.eventually (gt_mem_nhds (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [hpos] with k hk
    have hp := (div_lt_iff₀ (hn' k)).1 hk
    have hL : 0 < L k := by rw [he]; linarith
    have hh : L k ≤ U k := by dsimp only [L,U]; exact_mod_cast (coneTau_two_bounds (G k)).1
    exact (le_div_iff₀ hL).2 (by simpa using hh)
  · filter_upwards [hpos] with k hk
    have hp := (div_lt_iff₀ (hn' k)).1 hk
    have hL : 0 < L k := by rw [he]; linarith
    have hh : U k ≤ n k := by dsimp only [n,U]; exact_mod_cast (coneTau_two_bounds (G k)).2
    have heq : 1/(1-a k/n k) = n k/L k := by
      rw [he]
      have hden : n k-a k ≠ 0 := by linarith
      field_simp [(hn' k).ne',hden] <;> ring
    rw [heq]
    exact div_le_div_of_nonneg_right hh hL.le

#print axioms coneTau_one
#print axioms cone_ratio_limit


/-- Adjoin a single universal vertex, represented by none. -/
def coneGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | none, none => False
    | some a, some b => G.Adj a b
    | _, _ => True
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · trivial
    · trivial
    · exact (show G.Adj _ _ from h).symm⟩
  loopless := ⟨by rintro (_|a) h; exact h; exact G.loopless.irrefl a h⟩

theorem cone_triangle_at_apex (G : SimpleGraph V) (v w : V) :
    (coneGraph G).Adj none (some v) ∧ (coneGraph G).Adj none (some w) ∧
      (coneGraph G).Adj (some v) (some w) ↔ G.Adj v w := by
  simp [coneGraph]

theorem cone_triangle_uses_apex (G : SimpleGraph V)
    (hFree : ∀ v w x, G.Adj v w → G.Adj v x → G.Adj w x → False)
    (v w x : Option V) (hv : (coneGraph G).Adj v w) (hw : (coneGraph G).Adj v x)
    (hx : (coneGraph G).Adj w x) : v = none ∨ w = none ∨ x = none := by
  cases v <;> cases w <;> cases x <;> simp [coneGraph] at *
  exact hFree _ _ _ hv hw hx

#print axioms cone_triangle_uses_apex

end RobustNorinSun





