module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset

namespace RobustNorinSun

variable {V : Type*} [Fintype V]

/-- Write the degrees of the marked graph as real numbers. -/
def markedDegree (S : V → V → Bool) (v : V) : ℝ :=
  ∑ w, if S v w then 1 else 0

/-- The degree of a vertex into the class of large marked degrees. -/
noncomputable def highDegree (S : V → V → Bool) (mu : ℝ) (v : V) : ℝ :=
  ∑ w, if S v w ∧ 2 * mu < markedDegree S w then 1 else 0

theorem high_degree_sum (S : V → V → Bool) (hsym : ∀ v w, S v w = S w v) (mu : ℝ) :
    (∑ v, highDegree S mu v) =
      ∑ v, if 2 * mu < markedDegree S v then markedDegree S v else 0 := by
  classical
  unfold highDegree
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases hw : 2 * mu < markedDegree S w
  · simp only [hw, ite_true, and_true]
    unfold markedDegree
    apply sum_congr rfl
    intro v _
    rw [hsym v w]
  · simp [hw]

theorem high_degree_square_sum (S : V → V → Bool) (hsym : ∀ v w, S v w = S w v)
    (mu : ℝ) (hmu : 0 ≤ mu) :
    (∑ v, (highDegree S mu v)^2) ≤ 4 * ∑ v, (markedDegree S v - mu)^2 := by
  classical
  let d := markedDegree S
  let a := highDegree S mu
  have ha (v : V) : 0 ≤ a v := by
    unfold a highDegree
    exact sum_nonneg fun w _ => by split <;> norm_num
  have had (v : V) : a v ≤ d v := by
    change (∑ w, if S v w ∧ 2 * mu < markedDegree S w then (1 : ℝ) else 0) ≤
      ∑ w, if S v w then (1 : ℝ) else 0
    apply sum_le_sum
    intro w _
    by_cases h : S v w <;> by_cases hhigh : 2*mu < markedDegree S w <;>
      simp [h, hhigh]
  have pointwise (v : V) :
      (a v)^2 ≤ 2 * mu * a v + (if 2*mu < d v then (d v-2*mu)*d v else 0) := by
    by_cases h : 2*mu < d v
    · rw [ite_eq_left h]
      have h₁ := mul_nonneg (sub_nonneg.mpr (had v)) (ha v)
      have h₂ := mul_nonneg (sub_nonneg.mpr (had v)) (sub_nonneg.mpr h.le)
      nlinarith only [h₁, h₂]
    · rw [ite_eq_right h, add_zero]
      have hle : a v ≤ 2*mu := (had v).trans (le_of_not_gt h)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (ha v)]
  calc
    _ ≤ ∑ v, (2 * mu * a v + (if 2*mu < d v then (d v-2*mu)*d v else 0)) :=
      sum_le_sum fun v _ => pointwise v
    _ = ∑ v, (if 2*mu < d v then d v^2 else 0) := by
      have htotal : (∑ x, a x) = ∑ x, if 2*mu < d x then d x else 0 :=
        high_degree_sum S hsym mu
      rw [sum_add_distrib, ← Finset.mul_sum, htotal, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      by_cases h : 2 * mu < d v
      · simp only [h, ite_true]
        nlinarith
      · simp only [h, ite_false, mul_zero, add_zero]
    _ ≤ 4 * ∑ v, (d v - mu)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro v _
      by_cases h : 2*mu < d v
      · rw [ite_eq_left h]
        have h₁ : 0 ≤ d v - 2*mu := sub_nonneg.mpr h.le
        have h₂ : 0 ≤ 3*d v - 2*mu := by linarith
        nlinarith only [mul_nonneg h₁ h₂]
      · rw [ite_eq_right h]
        nlinarith only [sq_nonneg (d v - mu)]

def markWeight (S : V → V → Bool) (x y : V) : ℝ :=
  if S x y then 1 else 0

def commonMarks (S : V → V → Bool) (p : V × V) : ℝ :=
  ∑ z, markWeight S z p.1 * markWeight S z p.2

theorem commonMarks_nonneg (S : V → V → Bool) (p : V × V) : 0 ≤ commonMarks S p := by
  unfold commonMarks
  apply sum_nonneg
  intro z _
  unfold markWeight
  split <;> split <;> norm_num

theorem commonMarks_le_left (S : V → V → Bool) (hsym : ∀ v w, S v w = S w v)
    (p : V × V) : commonMarks S p ≤ markedDegree S p.1 := by
  unfold commonMarks markedDegree
  apply sum_le_sum
  intro z _
  unfold markWeight
  rw [hsym p.1 z]
  by_cases h₁ : S z p.1 <;> by_cases h₂ : S z p.2 <;> simp [h₁, h₂]

theorem commonMarks_swap (S : V → V → Bool) (x y : V) :
    commonMarks S (x,y) = commonMarks S (y,x) := by
  unfold commonMarks
  exact sum_congr rfl fun z _ => mul_comm _ _

/-- All wedges with both endpoints high can be charged to the square
of the marked degree into the high class. -/
theorem highCommonMarks (S : V → V → Bool) (mu : ℝ) :
    (∑ p ∈ (univ : Finset (V × V)).filter
      (fun p => 2*mu < markedDegree S p.1 ∧ 2*mu < markedDegree S p.2), commonMarks S p) =
      ∑ v, (highDegree S mu v)^2 := by
  classical
  let I (z v : V) : ℝ := if S z v ∧ 2*mu < markedDegree S v then 1 else 0
  have pair (p : V × V) :
      (if 2*mu < markedDegree S p.1 ∧ 2*mu < markedDegree S p.2
        then commonMarks S p else 0) = ∑ z, I z p.1 * I z p.2 := by
    by_cases h₁ : 2*mu < markedDegree S p.1 <;> by_cases h₂ : 2*mu < markedDegree S p.2 <;>
      simp [I, commonMarks, markWeight, h₁, h₂]
  simp only [sum_filter, pair]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  change (∑ x, ∑ y, I z x * I z y) = (∑ x, I z x)^2
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two]

/-- Control of the full open-wedge count. The input pairs are ordered
and represent any selected set of nonedges with distinct endpoints. -/
theorem openWedgeBudget [DecidableEq V] (S : V → V → Bool)
    (hsym : ∀ v w, S v w = S w v) (mu : ℝ) (hmu : 0 ≤ mu)
    (missing : Finset (V × V)) :
    (∑ p ∈ missing, commonMarks S p) ≤
      2 * mu * missing.card + 4 * ∑ v, (markedDegree S v - mu)^2 := by
  classical
  let high (p : V × V) : Prop :=
    2*mu < markedDegree S p.1 ∧ 2*mu < markedDegree S p.2
  let _ : DecidablePred high := Classical.decPred _
  have hlow : (∑ p ∈ missing.filter (fun p => ¬high p), commonMarks S p) ≤
      2*mu*(missing.filter (fun p => ¬high p)).card := by
    rw [mul_comm]
    simp only [← nsmul_eq_mul, ← Finset.sum_const]
    apply sum_le_sum
    intro p hp
    have hn : ¬high p := (mem_filter.mp hp).2
    by_cases h : 2*mu < markedDegree S p.1
    · have hr : ¬2*mu < markedDegree S p.2 := fun h₂ => hn ⟨h,h₂⟩
      rw [commonMarks_swap S p.1 p.2]
      exact (commonMarks_le_left S hsym (p.2,p.1)).trans (le_of_not_gt hr)
    · exact (commonMarks_le_left S hsym p).trans (le_of_not_gt h)
  have hhigh : (∑ p ∈ missing.filter high, commonMarks S p) ≤
      ∑ v, (highDegree S mu v)^2 := by
    rw [← highCommonMarks S mu]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact hp.2
    · intro p _ _
      exact commonMarks_nonneg S p
  have hc : ((missing.filter (fun p => ¬high p)).card : ℝ) ≤ missing.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  have he := sum_filter_add_sum_filter_not missing high (commonMarks S)
  have hbound := high_degree_square_sum S hsym mu hmu
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*mu by linarith)
  nlinarith only [he, hlow, hhigh, hbound, hm]

theorem allCommonMarks (S : V → V → Bool) :
    (∑ p : V × V, commonMarks S p) = ∑ v, (markedDegree S v)^2 := by
  classical
  unfold commonMarks
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  change (∑ x, ∑ y, markWeight S z x * markWeight S z y) =
    (∑ x, markWeight S z x)^2
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two]

theorem commonMarks_diagonal (S : V → V → Bool) (hsym : ∀ v w, S v w = S w v) (x : V) :
    commonMarks S (x,x) = markedDegree S x := by
  unfold commonMarks markedDegree
  apply sum_congr rfl
  intro z _
  unfold markWeight
  rw [hsym z x]
  split <;> norm_num

/-- The open-wedge incidence estimate with explicit inputs for the handshake
and the closed-wedge charge. Nonedges are counted as ordered pairs. -/
theorem degreeSquareBudget [DecidableEq V] (G S : V → V → Bool)
    (hsym : ∀ v w, S v w = S w v) (m t mu : ℝ) (hmu : 0 ≤ mu)
    (hmarks : ∑ v, markedDegree S v = 2*m)
    (hclosed : (∑ p ∈ (univ : Finset (V × V)).filter
      (fun p => p.1 ≠ p.2 ∧ G p.1 p.2), commonMarks S p) ≤ t*m) :
    (∑ v, (markedDegree S v)^2) ≤
      (t+2)*m + 2*mu*((univ : Finset (V × V)).filter
        (fun p => p.1 ≠ p.2 ∧ !G p.1 p.2)).card +
      4 * ∑ v, (markedDegree S v-mu)^2 := by
  classical
  let op := (univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ !G p.1 p.2)
  let cl := (univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ G p.1 p.2)
  let diag := (univ : Finset (V × V)).filter (fun p => p.1 = p.2)
  have hd : (∑ p ∈ diag, commonMarks S p) = ∑ v, markedDegree S v := by
    unfold diag
    rw [sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [Finset.sum_ite_eq, ite_eq_left (mem_univ x), commonMarks_diagonal S hsym]
  have he : (∑ p : V × V, commonMarks S p) =
      (∑ p ∈ op, commonMarks S p) + (∑ p ∈ cl, commonMarks S p) +
        (∑ p ∈ diag, commonMarks S p) := by
    simp only [op, cl, diag, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p.1 = p.2 <;> cases hp : G p.1 p.2 <;> simp [h, hp]
  rw [allCommonMarks, hd, hmarks] at he
  have ho := openWedgeBudget S hsym mu hmu op
  change (∑ p ∈ cl, commonMarks S p) ≤ t*m at hclosed
  change _ ≤ (t+2)*m+2*mu*(op.card : ℝ)+_ 
  nlinarith only [he, ho, hclosed]

/-- A surviving pair of marks is governed by the two endpoints of the
price interval. -/
theorem cappedConflict_window (a B M : ℝ) :
    B < a ∧ M ≤ 1 - 2*a ↔ B < a ∧ a ≤ (1-M)/2 := by
  constructor
  · intro h
    exact ⟨h.1, by linarith [h.2]⟩
  · intro h
    exact ⟨h.1, by linarith [h.2]⟩

/-- Length bound for a triangle-pair conflict, after clipping to (0,1/3). -/
theorem cappedConflict_length (B M u : ℝ) (hu : 0 ≤ u) (h : 1-u ≤ M+2*B) :
    max 0 (min (1/3) ((1-M)/2) - max 0 B) ≤ u/2 := by
  apply max_le
  · linarith
  · have htop := min_le_right (1/3 : ℝ) ((1-M)/2)
    have hbottom := le_max_right (0 : ℝ) B
    linarith

#print axioms high_degree_sum
#print axioms high_degree_square_sum
#print axioms openWedgeBudget
#print axioms degreeSquareBudget
#print axioms cappedConflict_window
#print axioms cappedConflict_length

end RobustNorinSun
