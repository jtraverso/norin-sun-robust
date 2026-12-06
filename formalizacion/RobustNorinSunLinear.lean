module

public import PivotChoice
public import UniformCut
public import TriangleRestoration

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

universe u

/-- A symmetric three-color graph with no loops and a conflict bound.
Colors zero, one and two stand for a nonedge, an unmarked edge and a marked edge. -/
structure BoundedMarking {V : Type*} [Fintype V] (c : V → V → ℕ) (t : ℝ) : Prop where
  symm : ∀ u v, c u v = c v u
  diag : ∀ u, c u u = 0
  range : ∀ u v, c u v ≤ 2
  conflicts : conflictBound c t

noncomputable def linearBudget (t : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)^2/4 + RobustNorinSunDensity.cutConstant*n*t

/-- Robust Norin–Sun with an explicit linear correction, in the
ordered-pair representation of simple graphs. The cut cost counts each
marked edge and each internal graph edge once. -/
theorem robust_norin_sun_linear {V : Type u} [Fintype V]
    (c : V → V → ℕ) (t : ℝ) (ht : 0 ≤ t) (h : BoundedMarking c t) :
    ∃ cut : V → Bool, cutCost c cut ≤ linearBudget t (Fintype.card V) := by
  classical
  apply cut_by_induction (fun W _ (z : W → W → ℕ) => BoundedMarking z t)
    (linearBudget t) ?_ ?_ V c h
  · intro W _ z s hz
    exact ⟨fun a b => hz.symm a b, fun a => hz.diag a, fun a b => hz.range a b,
      conflictBound_restrict z t hz.conflicts (fun x => s x = none)⟩
  · intro W _ z hz
    let n : ℝ := Fintype.card W
    let C := RobustNorinSunDensity.cutConstant
    have hC : 3/4 ≤ C := RobustNorinSunDensity.cut_constant_bounds.1
    by_cases hsmall : numberMarked z ≤ C*n*t + missingPairs z/2 + n/4
    · left
      obtain ⟨cut, hcut⟩ := uniform_cut z hz.diag
      refine ⟨cut, ?_⟩
      change cutCost z cut ≤ n^2/4 + C*n*t
      linarith only [hcut, hsmall]
    have hn : 0 < Fintype.card W := by
      by_contra! hh
      have hzero : Fintype.card W = 0 := Nat.eq_zero_of_le_zero hh
      have hempty := Fintype.card_eq_zero_iff.mp hzero
      haveI : IsEmpty W := hempty
      exact hsmall (by simp [n, hzero, numberMarked, missingPairs])
    right
    by_cases htri : ∃ a b d, z a b = 2 ∧ z a d = 2 ∧ z b d = 2
    · obtain ⟨a,b,d,hab,had,hbd⟩ := htri
      obtain ⟨s, hcard, hcost⟩ := marked_triangle_block z hz.symm hz.diag hz.range
        t C ht hC hz.conflicts a b d hab had hbd
      refine ⟨s, hcard, ?_⟩
      dsimp only [linearBudget]
      linarith only [hcost]
    · let f (a b : W) : Fin 3 := ⟨z a b, Nat.lt_succ_of_le (hz.range a b)⟩
      have hcolor : colorVal f = z := rfl
      have hf (a b : W) : f a b = 2 ↔ z a b = 2 :=
        ⟨fun he => congrArg Fin.val he, fun he => Fin.ext he⟩
      have hno (a b d : W) (h₁ : f a b = 2) (h₂ : f a d = 2) : f b d ≠ 2 :=
        fun h₃ => htri ⟨a,b,d,(hf _ _).1 h₁,(hf _ _).1 h₂,(hf _ _).1 h₃⟩
      have hm : ∃ a b, f a b = 2 := by
        by_contra! hzero
        have hnon : ∀ a b, z a b ≠ 2 := fun a b he => hzero a b ((hf _ _).2 he)
        have hm0 : numberMarked z = 0 := by simp [numberMarked, mark, hnon]
        rw [hm0] at hsmall
        exact hsmall (by unfold missingPairs; positivity)
      obtain ⟨a,b,hab,hpivot⟩ := pivot_from_budget f
        (fun a b => Fin.ext (hz.symm a b)) (fun a => Fin.ext (hz.diag a)) hno t C hm
        (by rw [hcolor]; exact fun a b he => hz.conflicts a b ((hf a b).1 he))
        (by
          rw [hcolor]
          exact dense_colored_budget z hz.symm hz.diag t ht hz.conflicts hn (le_of_not_ge hsmall))
      rw [hcolor] at hpivot
      let s := prescribedSide z a b
      let k : ℕ := Fintype.card {x // s x = none}
      let U := (univ : Finset W).filter (fun w => s w ≠ none)
      have hU : 0 < U.card := card_pos.mpr ⟨b, by simp [U, s, prescribedSide, (hf _ _).1 hab]⟩
      have hcount : k + U.card = Fintype.card W := by
        dsimp only [k, U]
        rw [Fintype.card_subtype]
        exact card_filter_add_card_filter_not (s := univ) (fun w => s w = none)
      have hcount' : (k : ℝ) + U.card = n := by dsimp only [n]; exact_mod_cast hcount
      refine ⟨s, by change k < Fintype.card W; omega, ?_⟩
      have hc := pivot_cost_identity z hz.symm a b
      change blockCost z s = ((pivotExcess z a b : ℝ) + n^2-(k : ℝ)^2)/4 at hc
      change (pivotExcess z a b : ℝ) ≤ 4*C*t*(U.card : ℝ) at hpivot
      change (k : ℝ)^2/4 + C*k*t + blockCost z s ≤ n^2/4 + C*n*t
      have hh := congrArg (fun w : ℝ => C*t*w) hcount'
      linarith only [hc, hpivot, hh]

#print axioms robust_norin_sun_linear

end RobustNorinSun.FourPositions


