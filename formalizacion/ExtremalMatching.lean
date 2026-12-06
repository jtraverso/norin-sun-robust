module

public import ConflictWedgeCount

@[expose] public section

open Finset
open scoped Sym2

namespace RobustNorinSun

abbrev MatchingExample (k : ℕ) := (Fin k × Bool) ⊕ (Fin k × Bool)

def matchingMarks (k : ℕ) : SimpleGraph (MatchingExample k) where
  Adj x y := match x,y with
    | .inl _, .inr _ | .inr _, .inl _ => True
    | _, _ => False
  symm := ⟨by rintro (x|x) (y|y) <;> simp⟩
  loopless := ⟨by rintro (x|x) <;> simp⟩

def matchingAmbient (k : ℕ) : SimpleGraph (MatchingExample k) where
  Adj x y := match x,y with
    | .inl a, .inl b => a.1 = b.1 ∧ a.2 ≠ b.2
    | .inl _, .inr _ | .inr _, .inl _ => True
    | _, _ => False
  symm := ⟨by rintro (x|x) (y|y) <;> simp [eq_comm]⟩
  loopless := ⟨by rintro (x|x) <;> simp⟩

instance (k : ℕ) : DecidableRel (matchingMarks k).Adj := fun x y =>
  match x,y with
  | .inl _, .inl _ | .inr _, .inr _ => isFalse (fun h => h)
  | .inl _, .inr _ | .inr _, .inl _ => isTrue trivial

instance (k : ℕ) : DecidableRel (matchingAmbient k).Adj := fun x y =>
  match x,y with
  | .inl a, .inl b => inferInstanceAs (Decidable (a.1 = b.1 ∧ a.2 ≠ b.2))
  | .inr _, .inr _ => isFalse (fun h => h)
  | .inl _, .inr _ | .inr _, .inl _ => isTrue trivial

theorem matchingMarks_le (k : ℕ) : matchingMarks k ≤ matchingAmbient k :=
  fun x y => by cases x <;> cases y <;> simp [Finset.mem_filter, matchingMarks, matchingAmbient]

theorem matchingMarks_count (k : ℕ) :
    (Nat.card (matchingMarks k).edgeSet : ℝ) = (2*(k : ℝ))^2 := by
  rw [← ordered_card_edges]
  simp [Fintype.sum_sum_type, matchingMarks, nsmul_eq_mul, Fintype.card_prod] <;> ring

private theorem conflictsAt_swap {V : Type*} [Fintype V]
    (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj] (a b : V) :
    conflictsAt G S a b = conflictsAt G S b a := by unfold conflictsAt; rw [add_comm]

theorem matching_conflict_degree (k : ℕ) (x y : MatchingExample k) (h : (matchingMarks k).Adj x y) :
    conflictsAt (matchingAmbient k) (matchingMarks k) x y = 1 := by
  have hcross (a b : Fin k × Bool) : conflictsAt (matchingAmbient k) (matchingMarks k) (.inl a) (.inr b) = 1 := by
    unfold conflictsAt
    have he : ((univ : Finset (MatchingExample k)).filter
        (fun w => (matchingMarks k).Adj (.inl a) w ∧ (matchingAmbient k).Adj (.inr b) w)) = ∅ := by
      ext w
      rw [Finset.mem_filter]
      cases w <;> simp [matchingMarks, matchingAmbient]
    have hs : ((univ : Finset (MatchingExample k)).filter
        (fun w => (matchingMarks k).Adj (.inr b) w ∧ (matchingAmbient k).Adj (.inl a) w)) =
        {Sum.inl (a.1, !a.2)} := by
      ext w
      rw [Finset.mem_filter]
      rcases w with (w|w)
      · rcases a with ⟨i,p⟩
        rcases w with ⟨j,q⟩
        cases p <;> cases q <;> simp [Finset.mem_filter, matchingMarks, matchingAmbient, eq_comm]
      · simp [Finset.mem_filter, matchingMarks, matchingAmbient]
    rw [he, hs]
    simp
  cases x <;> cases y
  · exact False.elim h
  · exact hcross _ _
  · rw [conflictsAt_swap]
    exact hcross _ _
  · exact False.elim h

private def leftVertex {k : ℕ} (i : Fin k) (b : Bool) : MatchingExample k :=
  .inl (i,b)

private def crossCut {k : ℕ} : MatchingExample k → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

private def pairEdge {k : ℕ} (i : Fin k) : Sym2 (MatchingExample k) :=
  s(leftVertex i false, leftVertex i true)

private theorem pairEdge_injective {k : ℕ} : Function.Injective (@pairEdge k) := by
  intro i j h
  have hm : leftVertex i false ∈ pairEdge j := h ▸ Sym2.mem_mk_left _ _
  simpa [pairEdge, leftVertex] using hm

theorem matching_cut_attains (k : ℕ) :
    Nat.card (internalGraph (matchingAmbient k) crossCut).edgeSet = k := by
  classical
  let H := internalGraph (matchingAmbient k) crossCut
  letI : DecidableRel H.Adj := Classical.decRel _
  have hset : H.edgeFinset = (univ : Finset (Fin k)).image pairEdge := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, mem_image, mem_univ, true_and]
      change H.Adj x y ↔ ∃ i, pairEdge i = s(x,y)
      constructor
      · rintro h
        rcases x with (x|x) <;> rcases y with (y|y)
        · rcases x with ⟨i,p⟩
          rcases y with ⟨j,q⟩
          change (i = j ∧ p ≠ q) ∧ false = false at h
          obtain ⟨rfl,hpq⟩ := h.1
          cases p <;> cases q <;> simp at hpq
          · exact ⟨i, rfl⟩
          · exact ⟨i, Sym2.eq_swap⟩
        · exact Bool.false_ne_true h.2 |>.elim
        · exact Bool.false_ne_true h.2.symm |>.elim
        · exact (show False from h.1).elim
      · rintro ⟨i,hi⟩
        change s(x,y) ∈ H.edgeSet
        rw [← hi]
        exact ⟨⟨rfl, Bool.false_ne_true⟩, rfl⟩
  rw [Nat.card_eq_fintype_card, H.card_edgeSet, hset, card_image_of_injective _ pairEdge_injective]
  simp

theorem matching_cut_lower (k : ℕ) (c : MatchingExample k → Bool) :
    k ≤ Nat.card (internalGraph (matchingAmbient k) c).edgeSet := by
  classical
  by_cases h0 : k = 0
  · simp [h0]
  let r : MatchingExample k := .inr (⟨0,Nat.pos_of_ne_zero h0⟩,false)
  let e (i : Fin k) : Sym2 (MatchingExample k) :=
    if c (leftVertex i false) = c (leftVertex i true) then pairEdge i
    else if c (leftVertex i false) = c r then s(leftVertex i false,r)
    else s(leftVertex i true,r)
  have hx (i j : Fin k) (b : Bool) (h : leftVertex j b ∈ e i) : j = i := by
    unfold e at h
    split at h
    · simpa [pairEdge, leftVertex] using (show j = i from by
        simp [pairEdge, leftVertex] at h
        rcases h with ⟨h,_⟩ | ⟨h,_⟩ <;> exact h)
    · split at h <;> simp [leftVertex, r] at h <;> exact h.1
  have hin (i : Fin k) : ∃ b, leftVertex i b ∈ e i := by
    unfold e
    split
    · exact ⟨false, Sym2.mem_mk_left _ _⟩
    · split
      · exact ⟨false, Sym2.mem_mk_left _ _⟩
      · exact ⟨true, Sym2.mem_mk_left _ _⟩
  have he : Function.Injective e := by
    intro i j hij
    obtain ⟨b,hb⟩ := hin j
    exact (hx i j b (hij.symm ▸ hb)).symm
  let H := internalGraph (matchingAmbient k) c
  letI : DecidableRel H.Adj := Classical.decRel _
  have hm (i : Fin k) : e i ∈ H.edgeFinset := by
    apply SimpleGraph.mem_edgeFinset.mpr
    unfold e
    split
    next h =>
      exact ⟨⟨rfl,Bool.false_ne_true⟩,h⟩
    next h =>
      split
      next hr => exact ⟨trivial,hr⟩
      next hr =>
        have hlast : c (leftVertex i true) = c r := by
          cases h₁ : c (leftVertex i false) <;> cases h₂ : c (leftVertex i true) <;>
            cases h₃ : c r <;> simp_all
        exact ⟨trivial,hlast⟩
  have hsub : (univ : Finset (Fin k)).image e ⊆ H.edgeFinset := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact hm i
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ he, card_univ, Fintype.card_fin] at hcard
  change k ≤ Nat.card H.edgeSet
  rw [Nat.card_eq_fintype_card, H.card_edgeSet]
  exact hcard

theorem matching_linear_excess (k : ℕ) :
    ∃ c : MatchingExample k → Bool,
      (∀ d : MatchingExample k → Bool,
        Nat.card (internalGraph (matchingAmbient k) c).edgeSet ≤
          Nat.card (internalGraph (matchingAmbient k) d).edgeSet) ∧
      (Nat.card (matchingMarks k).edgeSet : ℝ) +
        Nat.card (internalGraph (matchingAmbient k) c).edgeSet -
        (Fintype.card (MatchingExample k) : ℝ)^2/4 = (Fintype.card (MatchingExample k) : ℝ)/4 := by
  refine ⟨crossCut, fun d => ?_, ?_⟩
  · rw [matching_cut_attains]
    exact matching_cut_lower k d
  · rw [matchingMarks_count, matching_cut_attains]
    simp [Fintype.card_sum, Fintype.card_prod] <;> ring

#print axioms matching_conflict_degree
#print axioms matching_linear_excess

end RobustNorinSun




