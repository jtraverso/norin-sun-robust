module

public import PivotRestoration
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

universe u

variable {V : Type u} [Fintype V]

theorem sum_restricted_pair (p : V → Prop) [DecidablePred p] (f : V → V → ℤ) :
    (∑ x : {x // p x}, ∑ y : {y // p y}, f x y) =
      ∑ x, ∑ y, if p x ∧ p y then f x y else 0 := by
  let F := (univ : Finset V).filter p
  have hF (x : V) : x ∈ F ↔ p x := by simp [F]
  calc
    _ = ∑ x : {x // p x}, ∑ y ∈ F, f x y := by
      apply sum_congr rfl
      intro x _
      exact (Finset.sum_subtype F hF (f x)).symm
    _ = ∑ x ∈ F, ∑ y ∈ F, f x y :=
      (Finset.sum_subtype F hF (fun x => ∑ y ∈ F, f x y)).symm
    _ = _ := by
      simp only [F, sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : p x <;> simp [hx]

noncomputable def cutCost (c : V → V → ℕ) (cut : V → Bool) : ℝ :=
  (∑ w, ∑ x, (orderedCost c cut w x : ℝ)) / 2

noncomputable def blockCost (c : V → V → ℕ) (s : V → Option Bool) : ℝ :=
  (∑ w, ∑ x, (restorationTerm c s w x : ℝ)) / 4

theorem lift_block (c : V → V → ℕ) (s : V → Option Bool)
    (cut : {x // s x = none} → Bool) :
    ∃ d : V → Bool, cutCost c d ≤
      cutCost (fun x y : {x // s x = none} => c x y) cut + blockCost c s := by
  classical
  let free (x : V) := if h : s x = none then cut ⟨x,h⟩ else false
  obtain ⟨d, hd⟩ := restore_ordered_cut c s free
  have hfree (x y : {x // s x = none}) : orderedCost c free x y =
      orderedCost (fun a b : {x // s x = none} => c a b) cut x y := by
    simp [orderedCost, mark, edge, free, x.property, y.property]
  have hsum : (∑ w, ∑ x, freePair s w x * orderedCost c free w x) =
      ∑ w : {x // s x = none}, ∑ x : {x // s x = none},
        orderedCost (fun a b : {x // s x = none} => c a b) cut w x := by
    simp only [← hfree]
    rw [sum_restricted_pair (fun x => s x = none)]
    apply sum_congr rfl
    intro w _
    apply sum_congr rfl
    intro x _
    unfold freePair
    split <;> simp
  rw [hsum] at hd
  have hreal := (Int.cast_le (R := ℝ)).mpr hd
  push_cast at hreal
  refine ⟨d, ?_⟩
  unfold cutCost blockCost
  linarith only [hreal]

theorem pivot_cost_identity (c : V → V → ℕ) (hs : ∀ u v, c u v = c v u) (u v : V) :
    let s := prescribedSide c u v
    let k : ℝ := Fintype.card {x // s x = none}
    blockCost c s = (pivotExcess c u v + (Fintype.card V : ℝ)^2 - k^2) / 4 := by
  classical
  dsimp only
  rw [show (pivotExcess c u v : ℝ) =
    ((∑ w, ∑ x, (restorationTerm c (prescribedSide c u v) w x +
      freePair (prescribedSide c u v) w x - 1)) : ℤ) by exact_mod_cast pivot_restoration c hs u v]
  let s := prescribedSide c u v
  have hfree : (∑ w, ∑ x, freePair s w x) = (Fintype.card {x // s x = none} : ℤ)^2 := by
    unfold freePair
    rw [← sum_restricted_pair (fun x => s x = none) (fun _ _ => 1)]
    simp [pow_two]
  change blockCost c s =
    (((∑ w, ∑ x, (restorationTerm c s w x + freePair s w x - 1)) : ℤ) +
      (Fintype.card V : ℝ)^2 - (Fintype.card {x // s x = none} : ℝ)^2) / 4
  simp only [sum_sub_distrib, sum_add_distrib, hfree, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  push_cast
  unfold blockCost
  ring

theorem cut_by_induction (P : ∀ (W : Type u) [Fintype W], (W → W → ℕ) → Prop)
    (B : ℕ → ℝ)
    (hrestrict : ∀ (W : Type u) [Fintype W] (c : W → W → ℕ)
      (s : W → Option Bool) (_ : P W c),
        P {x // s x = none} (fun x y => c x y))
    (hstep : ∀ (W : Type u) [Fintype W] (c : W → W → ℕ), P W c →
      (∃ cut, cutCost c cut ≤ B (Fintype.card W)) ∨
      ∃ s : W → Option Bool,
        Fintype.card {x // s x = none} < Fintype.card W ∧
          B (Fintype.card {x // s x = none}) + blockCost c s ≤ B (Fintype.card W)) :
    ∀ (W : Type u) [Fintype W] (c : W → W → ℕ), P W c →
      ∃ cut, cutCost c cut ≤ B (Fintype.card W) := by
  have aux (n : ℕ) : ∀ (W : Type u) [Fintype W] (c : W → W → ℕ),
      Fintype.card W = n → P W c → ∃ cut, cutCost c cut ≤ B (Fintype.card W) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ c hn hc
      rcases hstep W c hc with h | ⟨s, hs, hb⟩
      · exact h
      · obtain ⟨cut, hcut⟩ := ih _ (hn ▸ hs) {x // s x = none}
          (fun x y => c x y) rfl (hrestrict W c s hc)
        obtain ⟨d, hd⟩ := lift_block c s cut
        exact ⟨d, (hd.trans (add_le_add hcut le_rfl)).trans hb⟩
  intro W _ c hc
  exact aux _ W c rfl hc

#print axioms cut_by_induction
#print axioms pivot_cost_identity

end RobustNorinSun.FourPositions


