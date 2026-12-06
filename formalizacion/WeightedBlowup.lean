module

public import WeightedCutRounding
public import ConflictWedgeCount
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

open Finset

namespace RobustNorinSun

variable {V : Type*} [Fintype V]

noncomputable def adjWeight (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (x y : V) : ℝ := if G.Adj x y then w x * w y else 0

noncomputable def markedWeight (S : SimpleGraph V) [DecidableRel S.Adj] (w : V → ℝ) : ℝ :=
  (∑ x, ∑ y, adjWeight S w x y)/2

noncomputable def weightedCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (cut : V → Bool) : ℝ :=
  (∑ x, ∑ y, adjWeight G w x y * (sameSide (cut x) (cut y) : ℝ))/2

noncomputable def weightedDegree (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (w : V → ℝ) (x y : V) : ℝ :=
  ∑ z, ((if S.Adj x z ∧ G.Adj y z then w z else 0) +
        (if S.Adj y z ∧ G.Adj x z then w z else 0))

noncomputable def weightedConflicts (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (w : V → ℝ) : ℝ :=
  (∑ x, ∑ y, ∑ z, if S.Adj x y ∧ S.Adj x z ∧ G.Adj y z then w x*w y*w z else 0)/2

abbrev Clones (k : V → ℕ) := Σ x, Fin (k x)

def clonedGraph (G : SimpleGraph V) (k : V → ℕ) : SimpleGraph (Clones k) :=
  G.comap Sigma.fst

instance clonedGraph_decidable (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) :
    DecidableRel (clonedGraph G k).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a.1 b.1))

private def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by
  cases b <;> norm_num [bit]

private theorem bit_cost (a b : Bool) : (sameSide a b : ℝ) = sameProbability (bit a) (bit b) := by
  cases a <;> cases b <;> norm_num [sameSide, sameProbability, bit]

private theorem sum_pair_probability {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (a b : ℝ)
    (ha : ∑ x, p x = (Fintype.card X : ℝ)*a)
    (hb : ∑ y, q y = (Fintype.card Y : ℝ)*b) :
    (∑ x, ∑ y, sameProbability (p x) (q y)) =
      (Fintype.card X : ℝ)*(Fintype.card Y : ℝ)*sameProbability a b := by
  unfold sameProbability
  have ha' : (∑ x, (1-p x)) = (Fintype.card X : ℝ)*(1-a) := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, card_univ, ha]
    ring
  have hb' : (∑ y, (1-q y)) = (Fintype.card Y : ℝ)*(1-b) := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, card_univ, hb]
    ring
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, ha, hb, ha', hb']
  ring

/-- Each cut of the blow-up has a cut on the original vertices with no greater
cost when their weights equal the sizes of the clone classes. -/
theorem cut_of_clones (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ)
    (cut : Clones k → Bool) :
    ∃ d : V → Bool, weightedCut G (fun x => k x) d ≤
      Nat.card (internalGraph (clonedGraph G k) cut).edgeSet := by
  classical
  let c (x : V) : ℝ := ∑ i : Fin (k x), bit (cut ⟨x,i⟩)
  have hc (x : V) : 0 ≤ c x ∧ c x ≤ k x := by
    constructor
    · exact sum_nonneg (fun i _ => (bit_bounds (cut ⟨x,i⟩)).1)
    · simpa using (sum_le_sum (s := (univ : Finset (Fin (k x))))
        (fun i _ => (bit_bounds (cut ⟨x,i⟩)).2))
  let p (x : V) := c x / k x
  have hp (x : V) : p x ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hx : k x = 0
    · simp [p, hx]
    · have hx' : 0 < (k x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx
      exact ⟨div_nonneg (hc x).1 hx'.le, (div_le_iff₀ hx').2 (by simpa using (hc x).2)⟩
  have hmean (x : V) : c x = (k x : ℝ)*p x := by
    by_cases hx : k x = 0
    · have h0 : c x = 0 := le_antisymm (by simpa [hx] using (hc x).2) (hc x).1
      simp [h0, hx]
    · have hne : (k x : ℝ) ≠ 0 := by exact_mod_cast hx
      simp only [p]
      field_simp
  let w (x : V) : ℝ := k x
  obtain ⟨d, hd⟩ := round_mixedCutCost (adjWeight G w) (by intro x; simp [adjWeight]) p hp
  let H := internalGraph (clonedGraph G k) cut
  letI : DecidableRel H.Adj := Classical.decRel _
  have hcard := ordered_card_edges H
  have hpair (x y : V) :
      (∑ i : Fin (k x), ∑ j : Fin (k y),
        if H.Adj ⟨x,i⟩ ⟨y,j⟩ then (1 : ℝ) else 0) =
        adjWeight G w x y * sameProbability (p x) (p y) := by
    have he (i : Fin (k x)) (j : Fin (k y)) :
        (if H.Adj ⟨x,i⟩ ⟨y,j⟩ then (1 : ℝ) else 0) =
          if G.Adj x y then sameProbability (bit (cut ⟨x,i⟩)) (bit (cut ⟨y,j⟩)) else 0 := by
      by_cases hg : G.Adj x y <;> by_cases hcut : cut ⟨x,i⟩ = cut ⟨y,j⟩ <;>
        simp [H, internalGraph, clonedGraph, SimpleGraph.comap, hg, hcut, ← bit_cost, sameSide]
    simp only [he, adjWeight]
    by_cases hg : G.Adj x y
    · simp only [hg, ite_true]
      simpa only [Fintype.card_fin, w] using sum_pair_probability
        (fun i : Fin (k x) => bit (cut ⟨x,i⟩)) (fun j : Fin (k y) => bit (cut ⟨y,j⟩))
        (p x) (p y) (by simpa only [Fintype.card_fin] using hmean x)
        (by simpa only [Fintype.card_fin] using hmean y)
    · simp [hg]
  have hexp :
      (∑ u : Clones k, ∑ v : Clones k, if H.Adj u v then (1 : ℝ) else 0) =
        mixedCutCost (adjWeight G w) p := by
    simp only [Fintype.sum_sigma, mixedCutCost]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => hpair x y)
  rw [hexp] at hcard
  refine ⟨d, ?_⟩
  change weightedCut G w d ≤ Nat.card H.edgeSet
  unfold weightedCut
  linarith only [hd, hcard]

theorem markedWeight_clones (S : SimpleGraph V) [DecidableRel S.Adj] (k : V → ℕ) :
    markedWeight S (fun x => k x) =
      Nat.card (clonedGraph S k).edgeSet := by
  let T := clonedGraph S k
  rw [← ordered_card_edges T]
  unfold markedWeight
  congr 1
  simp only [Fintype.sum_sigma]
  symm
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases h : S.Adj x y <;>
    simp [T, clonedGraph, SimpleGraph.comap, adjWeight, h, nsmul_eq_mul]

theorem weightedDegree_clones (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (k : V → ℕ) (x y : Clones k) :
    let H := clonedGraph G k
    let T := clonedGraph S k
    (conflictsAt H T x y : ℝ) = weightedDegree G S (fun x => k x) x.1 y.1 := by
  dsimp only
  simp only [conflictsAt, card_filter, Nat.cast_add, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ← sum_add_distrib, Fintype.sum_sigma, weightedDegree]
  apply sum_congr rfl
  intro z _
  by_cases ha : S.Adj x.1 z ∧ G.Adj y.1 z <;>
    by_cases hb : S.Adj y.1 z ∧ G.Adj x.1 z <;>
    simp [clonedGraph, SimpleGraph.comap, ha, hb, nsmul_eq_mul]

theorem weightedConflicts_clones (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (k : V → ℕ) :
    let H := clonedGraph G k
    let T := clonedGraph S k
    numConflicts H T = weightedConflicts G S (fun x => k x) := by
  dsimp only
  rw [numConflicts_wedges]
  unfold weightedConflicts
  congr 1
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [sum_comm (s := (univ : Finset (Fin (k y)))) (t := (univ : Finset V))]
  rw [sum_comm (s := (univ : Finset (Fin (k x)))) (t := (univ : Finset V))]
  apply sum_congr rfl
  intro z _
  by_cases h : S.Adj x y ∧ S.Adj x z ∧ G.Adj y z <;>
    simp [clonedGraph, SimpleGraph.comap, h, nsmul_eq_mul] <;> ring

theorem exists_cut_weighted_nat (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (hSG : S ≤ G) (k : V → ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hconf : ∀ x y, S.Adj x y → 0 < k x → 0 < k y →
      weightedDegree G S (fun z => k z) x y ≤ t) :
    ∃ cut : V → Bool,
      markedWeight S (fun x => k x) + weightedCut G (fun x => k x) cut ≤
        (∑ x, (k x : ℝ))^2/4 + min
          (RobustNorinSunDensity.cutConstant * (∑ x, (k x : ℝ)) * t)
          (2*Real.sqrt (RobustNorinSunDensity.cutConstant * (∑ x, (k x : ℝ)) *
            weightedConflicts G S (fun x => k x))) := by
  classical
  let H := clonedGraph G k
  let T := clonedGraph S k
  have hTH : T ≤ H := fun _ _ hab => hSG hab
  obtain ⟨c, hc⟩ := exists_cut_robust_min H T hTH t ht (fun x y hxy => by
    rw [weightedDegree_clones G S k x y]
    exact hconf x.1 y.1 hxy (Nat.zero_lt_of_lt x.2.isLt) (Nat.zero_lt_of_lt y.2.isLt))
  have hn : (Fintype.card (Clones k) : ℝ) = ∑ x, (k x : ℝ) := by
    simp [Clones, Fintype.card_sigma]
  rw [hn, weightedConflicts_clones G S k, ← markedWeight_clones S k] at hc
  obtain ⟨d, hd⟩ := cut_of_clones G k c
  exact ⟨d, (add_le_add le_rfl hd).trans hc⟩

#print axioms cut_of_clones
#print axioms exists_cut_weighted_nat

end RobustNorinSun



