module

public import ConflictWedgeCount
public import WeightedCutRounding
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset Filter
open scoped Topology Sym2

namespace RobustNorinSun

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The marking of a complete graph by its disjoint equal-size cliques. -/
def blockMarks (R : Type*) (h : ℕ) : SimpleGraph (R × Fin h) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (h : ℕ) : DecidableRel (blockMarks R h).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 = y.1 ∧ x.2 ≠ y.2))

private def fiberVertex (h : ℕ) (i : R) : Fin h ↪ (R × Fin h) :=
  ⟨fun x => (i,x), fun _ _ h => congrArg Prod.snd h⟩

private theorem card_marked_neighbors (h : ℕ) (x : R × Fin h) :
    ((univ : Finset (R × Fin h)).filter (fun y => (blockMarks R h).Adj x y)).card = h-1 := by
  have hh : ((univ : Finset (R × Fin h)).filter (fun y => (blockMarks R h).Adj x y)) =
      ((univ : Finset (Fin h)).erase x.2).map (fiberVertex h x.1) := by
    ext ⟨j,a⟩
    rw [mem_filter,Finset.mem_map]
    simp only [mem_univ,true_and,blockMarks,mem_erase, and_true]
    constructor
    · rintro ⟨rfl,hne⟩
      exact ⟨a,hne.symm,rfl⟩
    · rintro ⟨b,hb,he⟩
      change (x.1,b) = (j,a) at he
      cases he
      exact ⟨rfl,hb.symm⟩
  rw [hh,card_map,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem blockMarks_card (h : ℕ) (hh : 1 ≤ h) :
    (Nat.card (blockMarks R h).edgeSet : ℝ) = (Fintype.card (R × Fin h) : ℝ)*(h-1)/2 := by
  rw [← ordered_card_edges]
  have hp (x : R × Fin h) :
      (∑ y, if (blockMarks R h).Adj x y then (1 : ℝ) else 0) = (h : ℝ)-1 := by
    rw [sum_boole (R := ℝ), card_marked_neighbors, Nat.cast_sub hh]
    norm_num
  simp [hp,nsmul_eq_mul] <;> ring

private theorem card_marked_cross (h : ℕ) (x y : R × Fin h) (hxy : (blockMarks R h).Adj x y) :
    ((univ : Finset (R × Fin h)).filter (fun z =>
      (blockMarks R h).Adj x z ∧ (⊤ : SimpleGraph (R × Fin h)).Adj y z)).card = h-2 := by
  have hh : ((univ : Finset (R × Fin h)).filter (fun z =>
      (blockMarks R h).Adj x z ∧ (⊤ : SimpleGraph (R × Fin h)).Adj y z)) =
        (((univ : Finset (Fin h)).erase x.2).erase y.2).map (fiberVertex h x.1) := by
    ext ⟨j,a⟩
    rw [mem_filter,Finset.mem_map]
    simp only [mem_univ,true_and,blockMarks,SimpleGraph.top_adj,mem_erase,and_true]
    constructor
    · rintro ⟨⟨hj,hxa⟩,hya⟩
      refine ⟨a,⟨?_,hxa.symm⟩,?_⟩
      · intro hh
        exact hya (Prod.ext (hxy.1.symm.trans hj) hh.symm)
      · exact Prod.ext hj rfl
    · rintro ⟨b,⟨hby,hbx⟩,he⟩
      change (x.1,b) = (j,a) at he
      cases he
      exact ⟨⟨rfl,hbx.symm⟩,fun h => hby (congrArg Prod.snd h).symm⟩
  have hy : y.2 ∈ (univ : Finset (Fin h)).erase x.2 := mem_erase.mpr ⟨hxy.2.symm,mem_univ _⟩
  rw [hh,card_map,card_erase_of_mem hy,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem block_conflictDegree (h : ℕ) (x y : R × Fin h) (hxy : (blockMarks R h).Adj x y) :
    conflictsAt (⊤ : SimpleGraph (R × Fin h)) (blockMarks R h) x y = 2*(h-2) := by
  unfold conflictsAt
  rw [card_marked_cross h x y hxy, card_marked_cross h y x hxy.symm]
  omega

theorem block_conflict_count (h : ℕ) (hh : 2 ≤ h) :
    numConflicts (⊤ : SimpleGraph (R × Fin h)) (blockMarks R h) =
      (Fintype.card (R × Fin h) : ℝ)*(h-1)*(h-2)/2 := by
  classical
  let S := blockMarks R h
  let G : SimpleGraph (R × Fin h) := ⊤
  have hdeg (e : Sym2 (R × Fin h)) (he : e ∈ S.edgeFinset) :
      degree (edgeConflict G) S.edgeFinset e = 2*(h-2) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : S.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      rw [degree_edgeConflict G S x y hxy.ne]
      exact block_conflictDegree h x y hxy
  have hsum : (∑ e ∈ S.edgeFinset, degree (edgeConflict G) S.edgeFinset e) =
      (S.edgeFinset.card * (2*(h-2)) : ℕ) := by
    exact sum_const_nat hdeg
  change ((orderedConflicts (edgeConflict G) S.edgeFinset : ℕ) : ℝ)/2 = _
  unfold orderedConflicts
  rw [hsum]
  have hm : (S.edgeFinset.card : ℝ) = (Fintype.card (R × Fin h) : ℝ)*(h-1)/2 := by
    rw [S.edgeFinset_card, ← Nat.card_eq_fintype_card]
    exact blockMarks_card h (by omega)
  push_cast [Nat.cast_sub hh]
  rw [hm]
  ring

#print axioms blockMarks_card
#print axioms block_conflict_count


variable {V : Type*} [Fintype V]

noncomputable def trueMass (c : V → Bool) : ℝ := ∑ x, if c x then (1 : ℝ) else 0

theorem complete_cut_cost (c : V → Bool) :
    let n : ℝ := Fintype.card V
    let a := trueMass c
    (Nat.card (internalGraph (⊤ : SimpleGraph V) c).edgeSet : ℝ) =
      (a^2+(n-a)^2-n)/2 := by
  classical
  let d (x : V) : ℝ := if c x then 1 else 0
  let H := internalGraph (⊤ : SimpleGraph V) c
  letI : DecidableRel H.Adj := Classical.decRel _
  change (Nat.card H.edgeSet : ℝ) = _
  rw [← ordered_card_edges H]
  have he (x y : V) : (if H.Adj x y then (1 : ℝ) else 0) =
      sameProbability (d x) (d y) - (if x=y then (1 : ℝ) else 0) := by
    by_cases h : x=y
    · subst y
      cases hx : c x <;> norm_num [H,d,internalGraph,sameProbability,SimpleGraph.top_adj,hx]
    · cases hx : c x <;> cases hy : c y <;>
        norm_num [H,d,internalGraph,sameProbability,SimpleGraph.top_adj,h,hx,hy]
  have hs : (∑ x, (1-d x)) = (Fintype.card V : ℝ)-trueMass c := by
    simp [d,trueMass,sum_sub_distrib,nsmul_eq_mul]
  simp only [he,sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sameProbability, sum_add_distrib, ←mul_sum, ←sum_mul,hs]
  change ((trueMass c*trueMass c +
    ((Fintype.card V : ℝ)-trueMass c)*((Fintype.card V : ℝ)-trueMass c)) - Fintype.card V)/2 = _
  ring

theorem complete_cut_lower (c : V → Bool) :
    (Fintype.card V : ℝ)^2/4 - Fintype.card V/2 ≤
      Nat.card (internalGraph (⊤ : SimpleGraph V) c).edgeSet := by
  rw [complete_cut_cost]
  nlinarith only [sq_nonneg (trueMass c-(Fintype.card V : ℝ)/2)]

abbrev BlockSequence (r h : ℕ) := (Bool × Fin r) × Fin h

theorem balanced_complete_cut (r h : ℕ) :
    ∃ c : BlockSequence r h → Bool,
      (Nat.card (internalGraph (⊤ : SimpleGraph (BlockSequence r h)) c).edgeSet : ℝ) =
        (Fintype.card (BlockSequence r h) : ℝ)^2/4 - Fintype.card (BlockSequence r h)/2 := by
  let c (x : BlockSequence r h) := x.1.1
  refine ⟨c,?_⟩
  rw [complete_cut_cost]
  have hmass : trueMass c = (Fintype.card (BlockSequence r h) : ℝ)/2 := by
    unfold trueMass
    simp only [BlockSequence,Fintype.sum_prod_type,c]
    rw [Fintype.sum_bool]
    simp [BlockSequence,Fintype.card_prod,nsmul_eq_mul] <;> ring
  rw [hmass]
  ring

/-- Exact excess of the equal-clique markings on a balanced complete graph. -/
theorem block_excess_attained (r h : ℕ) (hh : 2 ≤ h) :
    ∃ c : BlockSequence r h → Bool,
      (∀ d : BlockSequence r h → Bool,
        Nat.card (internalGraph (⊤ : SimpleGraph (BlockSequence r h)) c).edgeSet ≤
          Nat.card (internalGraph (⊤ : SimpleGraph (BlockSequence r h)) d).edgeSet) ∧
      (Nat.card (blockMarks (Bool × Fin r) h).edgeSet : ℝ) +
        Nat.card (internalGraph (⊤ : SimpleGraph (BlockSequence r h)) c).edgeSet -
        (Fintype.card (BlockSequence r h) : ℝ)^2/4 =
        (Fintype.card (BlockSequence r h) : ℝ)*(h-2)/2 := by
  obtain ⟨c,hc⟩ := balanced_complete_cut r h
  refine ⟨c,fun d => ?_,?_⟩
  · have h := complete_cut_lower d
    rw [← hc] at h
    exact_mod_cast h
  · rw [hc, blockMarks_card h (by omega)]
    ring

private theorem tendsto_nat_inverse_offset (a : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ)+a)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  refine tendsto_atTop.2 (fun c => (eventually_ge_atTop ⌈c-a⌉₊).mono ?_)
  intro k hk
  have h : (⌈c-a⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith only [Nat.le_ceil (c-a),h]

/-- As the number of blocks and their size both diverge, the normalized
conflict count vanishes, while the excess divided by √(nQ) stays positive. -/
theorem block_scale_limits :
    let n (k : ℕ) : ℝ := Fintype.card (BlockSequence (k+1) (k+3))
    let Q (k : ℕ) := numConflicts (⊤ : SimpleGraph (BlockSequence (k+1) (k+3)))
      (blockMarks (Bool × Fin (k+1)) (k+3))
    let excess (k : ℕ) : ℝ := n k*((k : ℝ)+1)/2
    Tendsto (fun k => Q k/(n k)^3) atTop (𝓝 0) ∧
      Tendsto (fun k => excess k/Real.sqrt (n k*Q k)) atTop (𝓝 (1/Real.sqrt 2)) := by
  dsimp only
  let n (k : ℕ) : ℝ := Fintype.card (BlockSequence (k+1) (k+3))
  let Q (k : ℕ) := numConflicts (⊤ : SimpleGraph (BlockSequence (k+1) (k+3)))
    (blockMarks (Bool × Fin (k+1)) (k+3))
  have hn (k : ℕ) : n k = 2*((k : ℝ)+1)*((k : ℝ)+3) := by
    simp [n,BlockSequence,Fintype.card_prod] <;> ring
  have hQ (k : ℕ) : Q k = n k*((k : ℝ)+2)*((k : ℝ)+1)/2 := by
    unfold Q
    rw [block_conflict_count (k+3) (by omega)]
    push_cast
    change n k * _ * _ / 2 = _
    ring
  change Tendsto (fun k => Q k/(n k)^3) atTop (𝓝 0) ∧
    Tendsto (fun k => (n k*((k : ℝ)+1)/2)/Real.sqrt (n k*Q k)) atTop (𝓝 (1/Real.sqrt 2))
  constructor
  · have hlim : Tendsto (fun k : ℕ => (((k : ℝ)+1)⁻¹)^2/8 *
        (1-((k : ℝ)+3)⁻¹)*(1-2*((k : ℝ)+3)⁻¹)) atTop (𝓝 0) := by
      have h₁ := (tendsto_nat_inverse_offset 1).pow 2
      have h₃ := tendsto_nat_inverse_offset 3
      simpa using ((h₁.div_const 8).mul (tendsto_const_nhds.sub h₃)).mul
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul h₃))
    convert hlim using 1
    funext k
    rw [hQ, hn]
    have ha : (0:ℝ)<(k:ℝ)+1 := by positivity
    have hb : (0:ℝ)<(k:ℝ)+3 := by positivity
    field_simp [ha.ne',hb.ne'] <;> ring
  · have he (k : ℕ) : (n k*((k : ℝ)+1)/2)/Real.sqrt (n k*Q k) =
        Real.sqrt ((1-((k : ℝ)+2)⁻¹)/2) := by
      have ha : (0:ℝ)<(k:ℝ)+1 := by positivity
      have hb : (0:ℝ)<(k:ℝ)+2 := by positivity
      have hn0 : 0 < n k := by rw [hn]; positivity
      have harg : 0 ≤ (1-((k : ℝ)+2)⁻¹)/2 := by
        have h := (inv_le_one₀ hb).2 (show (1:ℝ)≤(k:ℝ)+2 by linarith only [Nat.cast_nonneg (α := ℝ) k])
        linarith only [h]
      have hpos : 0 < n k*Q k := by rw [hQ]; positivity
      apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
      rw [div_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt harg, hQ]
      field_simp [hn0.ne',ha.ne',hb.ne'] <;> ring
    simp_rw [he]
    have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_nat_inverse_offset 2)).div_const 2).sqrt
    have heq : Real.sqrt ((1:ℝ)/2) = 1/Real.sqrt 2 := by rw [Real.sqrt_div (by norm_num)]; simp
    simpa [heq] using hlim

#print axioms block_excess_attained
#print axioms block_scale_limits

end RobustNorinSun





