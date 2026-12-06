module

public import RobustCutInduction
public import ColoredBudget
public import Mathlib.Tactic.IntervalCases

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

variable {V : Type*} [Fintype V] [DecidableEq V]

private def triangleSide (a b d x : V) : Option Bool :=
  if x = a ∨ x = b then some false else if x = d then some true else none

private theorem sum_complement (T : Finset V) (f : V → ℝ) :
    (∑ x : V, f x) = (∑ x ∈ T, f x) + ∑ x ∈ univ \ T, f x := by
  have hh := sum_sdiff (f := f) (subset_univ T)
  linarith only [hh]

theorem marked_triangle_block (c : V → V → ℕ)
    (hs : ∀ u v, c u v = c v u) (hd : ∀ u, c u u = 0)
    (hrange : ∀ u v, c u v ≤ 2)
    (t C : ℝ) (ht : 0 ≤ t) (hC : 3/4 ≤ C) (hconf : conflictBound c t)
    (a b d : V) (hab : c a b = 2) (had : c a d = 2) (hbd : c b d = 2) :
    ∃ s : V → Option Bool,
      let k : ℝ := Fintype.card {x // s x = none}
      let n : ℝ := Fintype.card V
      Fintype.card {x // s x = none} < Fintype.card V ∧
        blockCost c s ≤ (n^2-k^2)/4 + C*t*(n-k) := by
  classical
  have nab : a ≠ b := by rintro rfl; simp [hd] at hab
  have nad : a ≠ d := by rintro rfl; simp [hd] at had
  have nbd : b ≠ d := by rintro rfl; simp [hd] at hbd
  have hba : c b a = 2 := (hs b a).trans hab
  have hda : c d a = 2 := (hs d a).trans had
  have hdb : c d b = 2 := (hs d b).trans hbd
  let T : Finset V := {a,b,d}
  let R := univ \ T
  let s := triangleSide a b d
  have hsfree (x : V) : s x = none ↔ x ∈ R := by
    simp only [s, triangleSide, R, T, mem_sdiff, mem_univ, mem_insert, mem_singleton,
      true_and, not_or]
    by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : x = d <;>
      simp [ha, hb, hc, nad.symm, nbd.symm]
  have ha : s a = some false := by simp [s, triangleSide]
  have hb : s b = some false := by simp [s, triangleSide]
  have hc : s d = some true := by simp [s, triangleSide, nad.symm, nbd.symm]
  have hT : T.card = 3 := by simp [T, nab, nad, nbd]
  have hcard : R.card + 3 = Fintype.card V := by
    have h := card_sdiff_add_card_eq_card (subset_univ T)
    simpa [R, hT] using h
  have hfreecard : Fintype.card {x // s x = none} = R.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simpa only [mem_filter, mem_univ, true_and] using hsfree x
  let e (u v : V) : ℝ := edge c u v
  let m (u v : V) : ℝ := mark c u v
  let q (u v x : V) := m u x * e v x + m v x * e u x
  let cost (x y : V) : ℝ := restorationTerm c s x y
  have ce (u v : V) : e u v = e v u := by simp [e, edge, hs u v]
  have cm (u v : V) : m u v = m v u := by simp [m, mark, hs u v]
  have cs (x y : V) : cost x y = cost y x := by
    unfold cost restorationTerm
    cases hx : s x <;> cases hy : s y <;>
      simp [hx, hy, sameSide, eq_comm, hs x y, mark, edge]
  have htriangle (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hr : R = univ \ ({u,v,w} : Finset V))
      (h₁ : c u v = 2) (h₂ : c u w = 2) (h₃ : c v w = 2) :
      (∑ x ∈ R, q u v x) ≤ t-2 := by
    have hz (x : V) : q u v x = (mark c u x : ℝ) * edge c v x +
        (mark c v x : ℝ) * edge c u x := rfl
    have hall : (∑ x, q u v x) = (wedgeDegree c u v : ℝ) + wedgeDegree c v u := by
      simp only [hz, sum_add_distrib, wedgeDegree, Int.cast_sum, Int.cast_mul]
    have hin : (∑ x ∈ ({u,v,w} : Finset V), q u v x) = 2 := by
      norm_num [hz, Finset.sum_insert, huv, huw, hvw, mark, edge, hd, h₁, h₂, h₃, hs v u]
    have h := sum_complement ({u,v,w} : Finset V) (q u v)
    rw [← hr, hin, hall] at h
    linarith only [h, hconf u v h₁]
  have hqab := htriangle a b d nab nad nbd rfl hab had hbd
  have hqad := htriangle a d b nad nab nbd.symm (by ext x; simp [R, T, or_left_comm, or_comm]) had hab hdb
  have hqbd := htriangle b d a nbd nab.symm nad.symm (by ext x; simp [R, T, or_left_comm, or_comm]) hbd hba hda
  have hin : (∑ x ∈ T, ∑ y ∈ T, cost x y) = 16 := by
    norm_num [T, Finset.sum_insert, nab, nad, nbd, cost, restorationTerm, ha, hb, hc,
      sameSide, mark, edge, hd, hab, had, hbd, hba, hda, hdb]
  have hcross (x : V) (hx : x ∈ R) :
      2 * (∑ y ∈ T, cost y x) ≤ 6 + 3*(q a b x + q a d x + q b d x) := by
    have he : (∑ y ∈ T, cost y x) =
        e a x + e b x + e d x + 2*(m a x + m b x + m d x) := by
      simp [T, Finset.sum_insert, nab, nad, nbd, cost, restorationTerm, ha, hb, hc,
        (hsfree x).2 hx, e, m, Int.cast_add, Int.cast_mul]
      ring
    rw [he]
    dsimp only [q, e, m]
    have h₁ := hrange a x
    have h₂ := hrange b x
    have h₃ := hrange d x
    interval_cases ha' : c a x <;> interval_cases hb' : c b x <;>
      interval_cases hc' : c d x <;> norm_num [mark, edge, ha', hb', hc']
  have hwhole : (∑ x, ∑ y, cost x y) =
      16 + 2 * ∑ x ∈ R, ∑ y ∈ T, cost y x := by
    rw [sum_complement T]
    have he (x : V) : (∑ y, cost x y) = (∑ y ∈ T, cost x y) + ∑ y ∈ R, cost x y :=
      sum_complement T _
    simp only [he, sum_add_distrib, hin]
    rw [show (∑ x ∈ T, ∑ y ∈ R, cost x y) = ∑ x ∈ R, ∑ y ∈ T, cost y x
      from Finset.sum_comm]
    have hs' : (∑ x ∈ R, ∑ y ∈ T, cost x y) = ∑ x ∈ R, ∑ y ∈ T, cost y x := by
      apply sum_congr rfl
      intro x _
      exact sum_congr rfl (fun y _ => cs x y)
    have hz : (∑ x ∈ R, ∑ y ∈ R, cost x y) = 0 := by
      apply sum_eq_zero
      intro x hx
      apply sum_eq_zero
      intro y hy
      simp [cost, restorationTerm, (hsfree x).2 hx, (hsfree y).2 hy]
    rw [hs', hz]
    ring
  have hsum' : 2 * (∑ x ∈ R, ∑ y ∈ T, cost y x) ≤
      (R.card : ℝ)*6 + 3*((∑ x ∈ R, q a b x) + (∑ x ∈ R, q a d x) + ∑ x ∈ R, q b d x) := by
    simpa only [mul_add, mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] using
      sum_le_sum (fun x hx => hcross x hx)
  refine ⟨s, ?_, ?_⟩
  · rw [hfreecard, ← hcard]; omega
  · rw [hfreecard]
    unfold blockCost
    change (∑ x, ∑ y, cost x y) / 4 ≤ _
    rw [hwhole]
    have hcard' : (R.card : ℝ) + 3 = Fintype.card V := by exact_mod_cast hcard
    have hct := mul_le_mul_of_nonneg_right hC ht
    rw [← hcard']
    nlinarith only [hqab, hqad, hqbd, hsum', hct]

#print axioms marked_triangle_block

end RobustNorinSun.FourPositions




