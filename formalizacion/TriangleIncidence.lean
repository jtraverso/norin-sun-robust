module

public import CappedDualOptimum
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

open Finset
open scoped Sym2

namespace RobustNorinSun

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Triangle (G : SimpleGraph V) [DecidableRel G.Adj] := {s // s ∈ G.cliqueFinset 3}

def trianglePairs (s : Finset V) : Finset (Sym2 V) :=
  s.sym2.filter (fun e => ¬ e.IsDiag)

theorem trianglePairs_triple {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    trianglePairs {x,y,z} = {s(x,y),s(x,z),s(y,z)} := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [trianglePairs, mem_filter, Finset.mk_mem_sym2_iff, mem_insert, mem_singleton, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨⟨(rfl|rfl|rfl),(rfl|rfl|rfl)⟩,h⟩
      all_goals first | exact (h rfl).elim | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
        exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
        exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
    · rintro (h|h|h)
      · have hh := (@Sym2.mk_eq_mk_iff V (a,b) (x,y)).1 h
        rcases hh with hh | hh <;> cases hh <;> simp [hxy, Ne.symm hxy]
      · have hh := (@Sym2.mk_eq_mk_iff V (a,b) (x,z)).1 h
        rcases hh with hh | hh <;> cases hh <;> simp [hxz, Ne.symm hxz]
      · have hh := (@Sym2.mk_eq_mk_iff V (a,b) (y,z)).1 h
        rcases hh with hh | hh <;> cases hh <;> simp [hyz, Ne.symm hyz]

theorem trianglePairs_subset (G : SimpleGraph V) [DecidableRel G.Adj] (t : Triangle G) :
    trianglePairs t.1 ⊆ G.edgeFinset := by
  have h := (G.mem_cliqueFinset_iff.mp t.2).isClique
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [trianglePairs, mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
    exact SimpleGraph.mem_edgeFinset.mpr (show s(x,y) ∈ G.edgeSet from h he.1.1 he.1.2 he.2)

private def support (p : V × V × V) : Finset V := {p.1,p.2.1,p.2.2}

private def triangleTriples (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V × V) :=
  univ.filter (fun p => G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2)

private theorem triangle_fiber_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : Finset V) (ht : t ∈ G.cliqueFinset 3) :
    ((triangleTriples G).filter (fun p => support p = t)).card = 6 := by
  classical
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.1 (G.mem_cliqueFinset_iff.mp ht).card_eq
  have h := G.is3Clique_triple_iff.1 (G.mem_cliqueFinset_iff.mp ht)
  have hh : (triangleTriples G).filter (fun p => support p = {x,y,z}) =
      {(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)} := by
    ext p
    rcases p with ⟨a,b,c⟩
    rw [mem_filter, triangleTriples, mem_filter]
    simp only [mem_univ, true_and, support, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hab,hac,hbc⟩,he⟩
      have ha : a = x ∨ a = y ∨ a = z := by
        have hm : a ∈ ({x,y,z} : Finset V) := he ▸ mem_insert_self _ _
        simpa only [mem_insert,mem_singleton] using hm
      have hb : b = x ∨ b = y ∨ b = z := by
        have hm : b ∈ ({x,y,z} : Finset V) := he ▸ mem_insert_of_mem (mem_insert_self _ _)
        simpa only [mem_insert,mem_singleton] using hm
      have hc : c = x ∨ c = y ∨ c = z := by
        have hm : c ∈ ({x,y,z} : Finset V) := he ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        simpa only [mem_insert,mem_singleton] using hm
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
        rcases hc with rfl|rfl|rfl <;> simp_all
    · rintro (hp|hp|hp|hp|hp|hp) <;> cases hp <;> constructor
      all_goals first
        | exact ⟨by first | exact h.1 | exact h.1.symm | exact h.2.1 | exact h.2.1.symm | exact h.2.2 | exact h.2.2.symm,
                 by first | exact h.1 | exact h.1.symm | exact h.2.1 | exact h.2.1.symm | exact h.2.2 | exact h.2.2.symm,
                 by first | exact h.1 | exact h.1.symm | exact h.2.1 | exact h.2.1.symm | exact h.2.2 | exact h.2.2.symm⟩
        | ext i; simp only [mem_insert,mem_singleton] <;> tauto
  rw [hh]
  simp [card_insert_of_notMem, hxy, hxz, hyz, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]

/-- An ordered triple contributes six copies of the weight of its physical triangle. -/
theorem sum_ordered_triangle_support (G : SimpleGraph V) [DecidableRel G.Adj] (f : Finset V → ℝ) :
    (∑ x, ∑ y, ∑ z, if G.Adj x y ∧ G.Adj x z ∧ G.Adj y z then f {x,y,z} else 0) =
      6*∑ t ∈ G.cliqueFinset 3, f t := by
  classical
  have hm : ∀ p ∈ triangleTriples G, support p ∈ G.cliqueFinset 3 := by
    intro p hp
    exact G.mem_cliqueFinset_iff.2 (G.is3Clique_triple_iff.2 (mem_filter.mp hp).2)
  calc
    _ = ∑ p ∈ triangleTriples G, f (support p) := by
      simp only [triangleTriples, sum_filter, Fintype.sum_prod_type, support]
    _ = ∑ t ∈ G.cliqueFinset 3, ∑ p ∈ (triangleTriples G).filter (fun p => support p = t),
        f (support p) := (sum_fiberwise_of_maps_to hm _).symm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      calc
        _ = ∑ _ ∈ (triangleTriples G).filter (fun p => support p = t), f t :=
          sum_congr rfl (fun p hp => congrArg f (mem_filter.mp hp).2)
        _ = _ := by simp [triangle_fiber_card G t ht,nsmul_eq_mul]

#print axioms sum_ordered_triangle_support

end RobustNorinSun



