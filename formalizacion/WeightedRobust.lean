module

public import WeightedBlowup
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

open Finset Filter
open scoped Topology

namespace RobustNorinSun

variable {V : Type*} [Fintype V]

noncomputable def weightedBudget (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (w : V → ℝ) (t : ℝ) : ℝ :=
  (∑ x, w x)^2/4 + min
    (RobustNorinSunDensity.cutConstant*(∑ x, w x)*t)
    (2*Real.sqrt (RobustNorinSunDensity.cutConstant*(∑ x, w x)*weightedConflicts G S w))

private theorem adjWeight_scale (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (w : V → ℝ) (x y : V) :
    adjWeight G (fun v => r*w v) x y = r^2*adjWeight G w x y := by
  unfold adjWeight
  split <;> ring

theorem markedWeight_scale (S : SimpleGraph V) [DecidableRel S.Adj]
    (r : ℝ) (w : V → ℝ) : markedWeight S (fun v => r*w v) = r^2*markedWeight S w := by
  unfold markedWeight
  simp only [adjWeight_scale, ← mul_sum]
  ring

theorem weightedCut_scale (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℝ) (w : V → ℝ) (cut : V → Bool) :
    weightedCut G (fun v => r*w v) cut = r^2*weightedCut G w cut := by
  unfold weightedCut
  simp only [adjWeight_scale, mul_assoc, ← mul_sum]
  ring

theorem weightedDegree_scale (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (r : ℝ) (w : V → ℝ) (x y : V) :
    weightedDegree G S (fun v => r*w v) x y = r*weightedDegree G S w x y := by
  unfold weightedDegree
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : S.Adj x z ∧ G.Adj y z <;> by_cases h' : S.Adj y z ∧ G.Adj x z <;>
    simp [h, h', mul_add]

theorem weightedConflicts_scale (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (r : ℝ) (w : V → ℝ) :
    weightedConflicts G S (fun v => r*w v) = r^3*weightedConflicts G S w := by
  unfold weightedConflicts
  rw [show r^3*((∑ x, ∑ y, ∑ z,
    if S.Adj x y ∧ S.Adj x z ∧ G.Adj y z then w x*w y*w z else 0)/2) =
      (r^3*(∑ x, ∑ y, ∑ z, if S.Adj x y ∧ S.Adj x z ∧ G.Adj y z then w x*w y*w z else 0))/2 by ring]
  simp only [mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  by_cases h : S.Adj x y ∧ S.Adj x z ∧ G.Adj y z <;> simp [h] <;> ring

private theorem weightedBudget_scale (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (r : ℝ) (w : V → ℝ) (t : ℝ) :
    weightedBudget G S (fun v => r*w v) (r*t) = r^2*weightedBudget G S w t := by
  unfold weightedBudget
  rw [weightedConflicts_scale]
  simp only [← mul_sum]
  let W := ∑ x, w x
  let Q := weightedConflicts G S w
  let C := RobustNorinSunDensity.cutConstant
  change (r*W)^2/4 + min (C*(r*W)*(r*t)) (2*Real.sqrt (C*(r*W)*(r^3*Q))) =
    r^2*(W^2/4 + min (C*W*t) (2*Real.sqrt (C*W*Q)))
  rw [show C*(r*W)*(r^3*Q) = (r^2)^2*(C*W*Q) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg r),
    show C*(r*W)*(r*t) = r^2*(C*W*t) by ring,
    show 2*(r^2*Real.sqrt (C*W*Q)) = r^2*(2*Real.sqrt (C*W*Q)) by ring,
    ← mul_min_of_nonneg _ _ (sq_nonneg r)]
  ring

theorem exists_cut_weighted_scaled (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (hSG : S ≤ G) (k : V → ℕ) (r : ℝ) (hr : 0 < r)
    (t : ℝ) (ht : 0 ≤ t)
    (hconf : ∀ x y, S.Adj x y → 0 < k x → 0 < k y →
      weightedDegree G S (fun z => r*k z) x y ≤ t) :
    ∃ cut : V → Bool, markedWeight S (fun x => r*k x) + weightedCut G (fun x => r*k x) cut ≤
      weightedBudget G S (fun x => r*k x) t := by
  obtain ⟨cut, hc⟩ := exists_cut_weighted_nat G S hSG k (t/r) (div_nonneg ht hr.le) (by
    intro x y hxy hx hy
    have h := hconf x y hxy hx hy
    rw [weightedDegree_scale] at h
    rw [le_div_iff₀ hr]
    rwa [mul_comm])
  change _ ≤ weightedBudget G S (fun x => k x) (t/r) at hc
  refine ⟨cut, ?_⟩
  rw [markedWeight_scale, weightedCut_scale, ← mul_add,
    show t = r*(t/r) by field_simp [hr.ne'],
    weightedBudget_scale]
  have he : r*(t/r)/r = t/r := mul_div_cancel_left₀ _ hr.ne'
  simpa only [he] using mul_le_mul_of_nonneg_left hc (sq_nonneg r)

private theorem continuous_adjWeight (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Continuous (fun w : V → ℝ => adjWeight G w x y) := by
  unfold adjWeight
  split
  · exact (continuous_apply x).mul (continuous_apply y)
  · exact continuous_const

private theorem continuous_markedWeight (S : SimpleGraph V) [DecidableRel S.Adj] :
    Continuous (markedWeight S : (V → ℝ) → ℝ) := by
  unfold markedWeight
  exact (continuous_finsetSum _ (fun x _ => continuous_finsetSum _
    (fun y _ => continuous_adjWeight S x y))).div_const _

private theorem continuous_weightedCut (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    Continuous (fun w : V → ℝ => weightedCut G w c) := by
  unfold weightedCut
  exact (continuous_finsetSum _ (fun x _ => continuous_finsetSum _
    (fun y _ => (continuous_adjWeight G x y).mul continuous_const))).div_const _

private theorem continuous_weightedDegree (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (x y : V) : Continuous (fun w : V → ℝ => weightedDegree G S w x y) := by
  unfold weightedDegree
  apply continuous_finsetSum
  intro z _
  apply Continuous.add <;> split
  · exact continuous_apply z
  · exact continuous_const
  · exact continuous_apply z
  · exact continuous_const

private theorem continuous_weightedConflicts (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] : Continuous (weightedConflicts G S : (V → ℝ) → ℝ) := by
  unfold weightedConflicts
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro y _
  apply continuous_finsetSum
  intro z _
  split
  · exact ((continuous_apply x).mul (continuous_apply y)).mul (continuous_apply z)
  · exact continuous_const

private theorem continuous_weightedBudget (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] : Continuous (fun p : (V → ℝ) × ℝ => weightedBudget G S p.1 p.2) := by
  unfold weightedBudget
  have hw : Continuous (fun p : (V → ℝ) × ℝ => ∑ x, p.1 x) :=
    continuous_finsetSum _ (fun x _ => (continuous_apply x).comp continuous_fst)
  have hC := continuous_const (y := RobustNorinSunDensity.cutConstant) |>.mul hw
  exact ((hw.pow 2).div_const 4).add
    ((hC.mul continuous_snd).min (continuous_const.mul
      ((hC.mul ((continuous_weightedConflicts G S).comp continuous_fst)).sqrt)))

private theorem tendsto_grid (w : ℝ) (hw : 0 ≤ w) :
    Tendsto (fun n : ℕ => (⌈((n : ℝ)+1)*w⌉₊ : ℝ)/((n : ℝ)+1)) atTop (𝓝 w) := by
  have ha : Tendsto (fun n : ℕ => ((n : ℝ)+1)) atTop atTop :=
    by exact tendsto_atTop.2 (fun c => (eventually_ge_atTop ⌈c⌉₊).mono (fun n hn => by linarith only [Nat.le_ceil c, (show (⌈c⌉₊ : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)]))
  have hb : Tendsto (fun n : ℕ => w + (((n : ℝ)+1))⁻¹) atTop (𝓝 (w+0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ha)
  rw [add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
  · intro n
    have hn : 0 < (n : ℝ)+1 := by positivity
    exact (le_div_iff₀ hn).2 (by simpa [mul_comm] using Nat.le_ceil (((n : ℝ)+1)*w))
  · intro n
    have hn : 0 < (n : ℝ)+1 := by positivity
    apply (div_le_iff₀ hn).2
    have h := Nat.ceil_lt_add_one (mul_nonneg hn.le hw)
    change (⌈((n : ℝ)+1)*w⌉₊ : ℝ) ≤ (w + ((n : ℝ)+1)⁻¹)*((n : ℝ)+1)
    calc
      _ ≤ ((n : ℝ)+1)*w + 1 := h.le
      _ = _ := by
        rw [show (w + ((n : ℝ)+1)⁻¹)*((n : ℝ)+1) =
          w*((n : ℝ)+1)+1 by rw [add_mul, inv_mul_cancel₀ hn.ne']]
        ring

/-- The robust inequality for arbitrary nonnegative real vertex weights.
Only marked edges with two positively weighted endpoints constrain t. -/
theorem exists_cut_weighted (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (hSG : S ≤ G) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (t : ℝ) (ht : 0 ≤ t)
    (hconf : ∀ x y, S.Adj x y → 0 < w x → 0 < w y → weightedDegree G S w x y ≤ t) :
    ∃ cut : V → Bool, markedWeight S w + weightedCut G w cut ≤ weightedBudget G S w t := by
  classical
  let k (n : ℕ) (x : V) : ℕ := ⌈((n : ℝ)+1)*w x⌉₊
  let w' (n : ℕ) (x : V) : ℝ := (k n x : ℝ)/((n : ℝ)+1)
  let error (p : V → ℝ) : ℝ := ∑ x, ∑ y, |weightedDegree G S p x y-weightedDegree G S w x y|
  have he_cont : Continuous error :=
    continuous_finsetSum _ (fun x _ => continuous_finsetSum _ (fun y _ =>
      ((continuous_weightedDegree G S x y).sub continuous_const).abs))
  have he_zero : error w = 0 := by simp [error]
  have hw' : Tendsto w' atTop (𝓝 w) := tendsto_pi_nhds.2 (fun x => tendsto_grid (w x) (hw x))
  have ht' : Tendsto (fun n => t+error (w' n)) atTop (𝓝 t) := by
    have he := (he_cont.tendsto w).comp hw'
    simpa only [he_zero, add_zero, Function.comp_apply] using tendsto_const_nhds.add he
  let closedCuts : Set ((V → ℝ) × ℝ) := ⋃ c : V → Bool,
    {p | markedWeight S p.1 + weightedCut G p.1 c ≤ weightedBudget G S p.1 p.2}
  have hclosed : IsClosed closedCuts := isClosed_iUnion_of_finite (fun c =>
    isClosed_le (((continuous_markedWeight S).comp continuous_fst).add
      ((continuous_weightedCut G c).comp continuous_fst)) (continuous_weightedBudget G S))
  have hgrid (n : ℕ) : (w' n,t+error (w' n)) ∈ closedCuts := by
    have hn : 0 < (n : ℝ)+1 := by positivity
    have hnn : 0 ≤ error (w' n) := sum_nonneg (fun x _ => sum_nonneg (fun y _ => abs_nonneg _))
    have hpos (x : V) (hx : 0 < k n x) : 0 < w x :=
      pos_of_mul_pos_right (Nat.ceil_pos.1 hx) hn.le
    have hdeg (x y : V) (hxy : S.Adj x y) (hx : 0 < k n x) (hy : 0 < k n y) :
        weightedDegree G S (w' n) x y ≤ t+error (w' n) := by
      have he₁ : |weightedDegree G S (w' n) x y-weightedDegree G S w x y| ≤
          ∑ j, |weightedDegree G S (w' n) x j-weightedDegree G S w x j| :=
        single_le_sum (f := fun j : V => |weightedDegree G S (w' n) x j-weightedDegree G S w x j|)
          (fun j _ => abs_nonneg _) (mem_univ y)
      have he₂ : (∑ j, |weightedDegree G S (w' n) x j-weightedDegree G S w x j|) ≤ error (w' n) :=
        single_le_sum (f := fun i : V => ∑ j, |weightedDegree G S (w' n) i j-weightedDegree G S w i j|)
          (fun i _ => sum_nonneg (fun j _ => abs_nonneg _)) (mem_univ x)
      linarith only [le_abs_self (weightedDegree G S (w' n) x y-weightedDegree G S w x y),
        he₁, he₂, hconf x y hxy (hpos x hx) (hpos y hy)]
    have heq : (fun x => ((n : ℝ)+1)⁻¹*k n x) = w' n := by
      funext x
      simp [w', div_eq_mul_inv, mul_comm]
    obtain ⟨c, hc⟩ := exists_cut_weighted_scaled G S hSG (k n) ((n : ℝ)+1)⁻¹
      (inv_pos.mpr hn) (t+error (w' n)) (add_nonneg ht hnn)
      (by rw [heq]; exact hdeg)
    rw [heq] at hc
    exact Set.mem_iUnion.mpr ⟨c, hc⟩
  have hh := hclosed.mem_of_tendsto (hw'.prodMk_nhds ht') (Eventually.of_forall hgrid)
  change (w,t) ∈ ⋃ c : V → Bool,
    {p : (V → ℝ) × ℝ | markedWeight S p.1 + weightedCut G p.1 c ≤ weightedBudget G S p.1 p.2} at hh
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hh
  exact ⟨c,hc⟩

#print axioms exists_cut_weighted

end RobustNorinSun



