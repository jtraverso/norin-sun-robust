module

public import FourPositionGlobal
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

variable {V : Type*} [Fintype V]

def markedDegreeInt (c : V → V → ℕ) (u : V) : ℤ :=
  ∑ v, mark c u v

def localExcess (c : V → V → ℕ) (u v w x : V) : ℤ :=
  let a := side c u v w
  let b := side c u v x
  (if a = b ∧ a ≠ 0 then 2 * edge c w x else 0) +
  (if a ≠ 0 ∧ b = 0 then 2 * edge c w x + 4 * mark c w x else 0) +
  (if a ≠ 0 ∧ b ≠ 0 then 2 * mark c w x else 0) +
  (if a = 0 ∧ b = 0 then 1 else 0) - 1

def imbalance (c : V → V → ℕ) (u v w : V) : ℤ :=
  mark c u w * (1 - edge c v w) - mark c v w * (1 - edge c u w)

def pivotExcess (c : V → V → ℕ) (u v : V) : ℤ :=
  ∑ w, ∑ x, localExcess c u v w x

def wedgeDegree (c : V → V → ℕ) (u v : V) : ℤ :=
  ∑ w, mark c u w * edge c v w

theorem score_pair_sum (c : V → V → ℕ) (u v : V) :
    (∑ w, ∑ x, score c (u,v,w,x)) =
      mark c u v * pivotExcess c u v +
      mark c u v * (markedDegreeInt c u - markedDegreeInt c v)^2 +
      2 * (1-mark c u v) * (∑ w, imbalance c u v w)^2 := by
  change (∑ w, ∑ x, (
    mark c u v * (localExcess c u v w x +
      (mark c u w - mark c v w) * (mark c u x - mark c v x)) +
    2 * (1 - mark c u v) * imbalance c u v w * imbalance c u v x)) = _
  simp only [mul_add, sum_add_distrib, ← mul_sum, ← sum_mul, pivotExcess,
    markedDegreeInt, ← sum_sub_distrib]
  ring

theorem weighted_pair_sum (c : V → V → ℕ) (u v : V) :
    (∑ w, ∑ x, weightedWedge c (u,v,w,x)) =
      ∑ w, mark c u v * mark c u w * edge c v w *
        (markedDegreeInt c u + markedDegreeInt c v + markedDegreeInt c w) := by
  apply sum_congr rfl
  intro w _
  simp only [weightedWedge, wedge, ← mul_sum, sum_add_distrib, markedDegreeInt]

theorem weighted_wedge_sum (c : V → V → ℕ) (hs : ∀ u v, c u v = c v u) :
    (∑ p : QuadOn V, weightedWedge c p) =
      ∑ u, ∑ v, mark c u v * wedgeDegree c u v *
        (markedDegreeInt c u + 2 * markedDegreeInt c v) := by
  simp only [Fintype.sum_prod_type, weighted_pair_sum]
  apply sum_congr rfl
  intro u _
  let f (v w : V) := mark c u v * mark c u w * edge c v w
  have hswap : ∀ v w, f v w = f w v := by
    intro v w
    unfold f edge
    rw [hs v w]
    ring
  have hvw : (∑ v, ∑ w, f v w * markedDegreeInt c w) =
      ∑ v, ∑ w, f v w * markedDegreeInt c v := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    rw [hswap w v]
  change (∑ v, ∑ w, f v w *
    (markedDegreeInt c u + markedDegreeInt c v + markedDegreeInt c w)) = _
  simp only [mul_add, sum_add_distrib, hvw]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have factor (k : ℤ) : (∑ w, f v w * k) = mark c u v * wedgeDegree c u v * k := by
    rw [← sum_mul]
    simp only [f, mul_assoc, ← mul_sum, wedgeDegree]
  simp only [sum_add_distrib, factor]
  ring

theorem certified_pivot_excess [DecidableEq V] (c : V → V → Fin 3)
    (hs : ∀ u v, c u v = c v u) (hd : ∀ u, c u u = 0)
    (ht : ∀ u v w, c u v = 2 → c u w = 2 → c v w ≠ 2) :
    let a := colorVal c
    (∑ u, ∑ v, mark a u v *
      (pivotExcess a u v + (markedDegreeInt a u - markedDegreeInt a v)^2)) ≤
    4 * ∑ u, ∑ v, mark a u v * wedgeDegree a u v *
      (markedDegreeInt a u + 2 * markedDegreeInt a v) := by
  classical
  dsimp only
  have h := (inequalities_on_graph c hs hd ht).2
  rw [weighted_wedge_sum (colorVal c) (fun u v => congrArg Fin.val (hs u v))] at h
  simp only [Fintype.sum_prod_type, score_pair_sum] at h
  apply le_trans _ h
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  rw [mul_add]
  have hm : 0 ≤ 1 - mark (colorVal c) u v := by
    unfold mark
    split <;> decide
  have hh := mul_nonneg (mul_nonneg (by decide : (0 : ℤ) ≤ 2) hm)
    (sq_nonneg (∑ w, imbalance (colorVal c) u v w))
  linarith only [hh]


/-- The ordered sum of the sizes of the pivot blocks is twice the
marked-degree square sum. -/
theorem pivotSize_sum (c : V → V → ℕ) (hs : ∀ u v, c u v = c v u) :
    (∑ u, ∑ v, mark c u v * (markedDegreeInt c u + markedDegreeInt c v)) =
      2 * ∑ u, (markedDegreeInt c u)^2 := by
  have hleft : (∑ u, ∑ v, mark c u v * markedDegreeInt c u) =
      ∑ u, (markedDegreeInt c u)^2 := by
    apply sum_congr rfl
    intro u _
    rw [← sum_mul]
    change markedDegreeInt c u * markedDegreeInt c u = _
    ring
  have hright : (∑ u, ∑ v, mark c u v * markedDegreeInt c v) =
      ∑ u, (markedDegreeInt c u)^2 := by
    rw [← hleft, Finset.sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    unfold mark
    rw [hs v u]
  simp only [mul_add, sum_add_distrib, hleft, hright]
  ring

theorem ordinary_wedge_handshake (c : V → V → ℕ) (hs : ∀ u v, c u v = c v u) :
    (∑ u, ∑ v, mark c u v * (wedgeDegree c u v + wedgeDegree c v u)) =
      2 * ∑ u, ∑ v, ∑ w, edge c v w * (mark c u v * mark c u w) := by
  have hswap : (∑ u, ∑ v, mark c u v * wedgeDegree c v u) =
      ∑ u, ∑ v, mark c u v * wedgeDegree c u v := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    unfold mark
    rw [hs v u]
  simp only [mul_add, sum_add_distrib, hswap, ← two_mul]
  congr 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold wedgeDegree
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  ring

#print axioms certified_pivot_excess

end RobustNorinSun.FourPositions





