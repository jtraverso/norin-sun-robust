module

public import PivotIncidence
public import WedgeAndPrice
public import RobustNorinSunDensity
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def numberMarked (c : V → V → ℕ) : ℝ :=
  (∑ u, ∑ v, (mark c u v : ℝ)) / 2

noncomputable def missingPairs (c : V → V → ℕ) : ℝ :=
  (((univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 = 0)).card : ℝ) / 2

def conflictBound (c : V → V → ℕ) (t : ℝ) : Prop :=
  ∀ u v, c u v = 2 → (wedgeDegree c u v : ℝ) + wedgeDegree c v u ≤ t

theorem conflictBound_restrict (c : V → V → ℕ) (t : ℝ)
    (h : conflictBound c t) (p : V → Prop) [DecidablePred p] :
    conflictBound (fun x y : {x // p x} => c x y) t := by
  classical
  intro u v huv
  have sub (a b : {x // p x}) :
      wedgeDegree (fun x y : {x // p x} => c x y) a b ≤ wedgeDegree c a b := by
    unfold wedgeDegree
    let F := (univ : Finset V).filter p
    change (∑ x : {x // p x}, mark c a x * edge c b x) ≤ _
    rw [← Finset.sum_subtype F (show ∀ x, x ∈ F ↔ p x by intro; simp [F])
      (fun x => mark c a x * edge c b x)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => by
      unfold mark edge
      split <;> split <;> decide)
  have h₁ : (wedgeDegree (fun x y : {x // p x} => c x y) u v : ℝ) ≤
      wedgeDegree c u v := by exact_mod_cast sub u v
  have h₂ : (wedgeDegree (fun x y : {x // p x} => c x y) v u : ℝ) ≤
      wedgeDegree c v u := by exact_mod_cast sub v u
  exact (add_le_add h₁ h₂).trans (h u v huv)

theorem dense_colored_budget (c : V → V → ℕ) (hs : ∀ u v, c u v = c v u)
    (hd : ∀ u, c u u = 0) (t : ℝ) (ht : 0 ≤ t)
    (hconf : conflictBound c t) (hn : 0 < Fintype.card V)
    (hbase : let n : ℝ := Fintype.card V
      RobustNorinSunDensity.cutConstant*n*t + missingPairs c/2 + n/4 ≤ numberMarked c) :
    (∑ u, ∑ v, (mark c u v : ℝ) *
      (3*t*((markedDegreeInt c u : ℝ)+markedDegreeInt c v) + t^2/4)) ≤
      4*RobustNorinSunDensity.cutConstant*t*(∑ u, ∑ v, (mark c u v : ℝ) *
        ((markedDegreeInt c u : ℝ)+markedDegreeInt c v)) := by
  classical
  let G (u v : V) : Bool := decide (c u v ≠ 0)
  let S (u v : V) : Bool := decide (c u v = 2)
  let n : ℝ := Fintype.card V
  let m := numberMarked c
  let M := missingPairs c
  let d (u : V) : ℝ := markedDegreeInt c u
  let D := ∑ u, (d u)^2
  let mu := 2*m/n
  have hn' : 0 < n := by dsimp only [n]; exact_mod_cast hn
  have hm0 : 0 ≤ m := by
    unfold m numberMarked
    apply div_nonneg _ (by norm_num)
    exact sum_nonneg fun u _ => sum_nonneg fun v _ => by unfold mark; split <;> norm_num
  have hmu0 : 0 ≤ mu := div_nonneg (by positivity) hn'.le
  have hmu : mu*n = 2*m := div_mul_cancel₀ _ hn'.ne'
  have hmark (u v : V) : RobustNorinSun.markWeight S u v = (mark c u v : ℝ) := by
    simp [RobustNorinSun.markWeight, S, mark]
  have hdegree (u : V) : RobustNorinSun.markedDegree S u = d u := by
    simp [RobustNorinSun.markedDegree, d, markedDegreeInt, ← hmark,
      RobustNorinSun.markWeight]
  have hsum : (∑ u, d u) = 2*m := by
    simp only [d, markedDegreeInt, Int.cast_sum, m, numberMarked]
    ring
  have hclosed :
      (∑ p ∈ (univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ G p.1 p.2),
        RobustNorinSun.commonMarks S p) ≤ t*m := by
    have he :
        (∑ p ∈ (univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ G p.1 p.2),
          RobustNorinSun.commonMarks S p) =
          ∑ u, ∑ v, ∑ w, (edge c v w : ℝ) * ((mark c u v : ℝ) * mark c u w) := by
      -- Expand the two endpoint indices and then exchange the center with them.
      simp only [sum_filter, Fintype.sum_prod_type, RobustNorinSun.commonMarks, hmark]
      have swap : (∑ v, ∑ w, ∑ u, (edge c v w : ℝ)*((mark c u v : ℝ)*mark c u w)) =
          ∑ u, ∑ v, ∑ w, (edge c v w : ℝ)*((mark c u v : ℝ)*mark c u w) := by
        calc
          _ = ∑ v, ∑ u, ∑ w, (edge c v w : ℝ)*((mark c u v : ℝ)*mark c u w) := by
            apply sum_congr rfl
            intro v _
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [← swap]
      apply sum_congr rfl
      intro v _
      apply sum_congr rfl
      intro w _
      by_cases h : c v w = 0
      · simp [G, edge, h]
      · have hne : v ≠ w := fun he => h (he ▸ hd v)
        simp [G, edge, h, hne]
    rw [he]
    have hh : (∑ u, ∑ v, (mark c u v : ℝ) *
        ((wedgeDegree c u v : ℝ) + wedgeDegree c v u)) =
        2 * ∑ u, ∑ v, ∑ w, (edge c v w : ℝ) * ((mark c u v : ℝ) * mark c u w) := by
      exact_mod_cast ordinary_wedge_handshake c hs
    have hc : (∑ u, ∑ v, (mark c u v : ℝ) *
        ((wedgeDegree c u v : ℝ) + wedgeDegree c v u)) ≤
        ∑ u, ∑ v, (mark c u v : ℝ) * t := by
      apply sum_le_sum
      intro u _
      apply sum_le_sum
      intro v _
      by_cases hu : c u v = 2
      · simpa [mark, hu] using hconf u v hu
      · simp [mark, hu]
    simp only [← sum_mul, ← sum_mul, m, numberMarked] at hc ⊢
    linarith only [hh, hc]
  have hg := RobustNorinSun.degreeSquareBudget G S
    (fun u v => by simp [S, hs u v]) m t mu hmu0 (by simpa only [hdegree] using hsum) hclosed
  have hremark : (∑ u, (d u-mu)^2) = D-2*mu*m := by
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, ← sum_mul, ← mul_sum, D]
    have hmuld := congrArg (fun x : ℝ => mu*x) hsum
    have hmulu := congrArg (fun x : ℝ => mu*x) hmu
    change mu * _ = _ at hmulu
    change _ + n * mu^2 = _
    nlinarith only [hmuld, hmulu]
  have hmiss : 2*mu*((univ : Finset (V × V)).filter
      (fun p => p.1 ≠ p.2 ∧ !G p.1 p.2)).card = 4*mu*M := by
    unfold M missingPairs
    simp [G]
    ring
  simp only [hdegree, hmiss, hremark] at hg
  have hD := RobustNorinSunDensity.dense_open_wedge_budget n m t D mu M (D-2*mu*m) RobustNorinSunDensity.cutConstant
    hmu rfl hg hbase hmu0
  have hp := RobustNorinSunDensity.pivot_after_open_wedges t m D ht (by linarith only [hD, hm0])
  have hsize : (∑ u, ∑ v, (mark c u v : ℝ) * (d u+d v)) = 2*D := by
    unfold D d
    exact_mod_cast pivotSize_sum c hs
  change (∑ u, ∑ v, (mark c u v : ℝ) * (3*t*(d u+d v) + t^2/4)) ≤ _
  have hsplit : (∑ u, ∑ v, (mark c u v : ℝ) * (3*t*(d u+d v) + t^2/4)) =
      3*t*(2*D) + t^2/4*(2*m) := by
    rw [← hsize, show 2*m = ∑ u, ∑ v, (mark c u v : ℝ) by unfold m numberMarked; ring]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  rw [hsplit, hsize]
  linarith only [hp]

#print axioms dense_colored_budget
#print axioms conflictBound_restrict

end RobustNorinSun.FourPositions




