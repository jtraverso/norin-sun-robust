module

public import RobustCutInduction
public import ColoredBudget

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

variable {V : Type*} [Fintype V] [DecidableEq V]

private def flipAt (u : V) : (V → Bool) ≃ (V → Bool) := by
  let f (g : V → Bool) := Function.update g u (!(g u))
  have hf : Function.Involutive f := by
    intro g
    funext x
    by_cases hx : x = u
    · subst x
      simp [f]
    · simp [f, Function.update_of_ne hx]
  exact ⟨f, f, hf, hf⟩

private theorem sameSide_sum (u v : V) (hne : u ≠ v) :
    2 * (∑ g : V → Bool, (sameSide (g u) (g v) : ℝ)) = Fintype.card (V → Bool) := by
  have hp (g : V → Bool) :
      (sameSide (g u) (g v) : ℝ) + sameSide (flipAt u g u) (flipAt u g v) = 1 := by
    change (_ + (sameSide (Function.update g u (!(g u)) u)
      (Function.update g u (!(g u)) v) : ℝ)) = _
    rw [Function.update_self, Function.update_of_ne hne.symm]
    cases h₁ : g u <;> cases h₂ : g v <;> norm_num [sameSide, h₁, h₂]
  have hswap := (flipAt u).sum_comp (fun g => (sameSide (g u) (g v) : ℝ))
  have he := sum_congr (s₁ := (univ : Finset (V → Bool))) rfl (fun g _ => hp g)
  simp only [sum_add_distrib, hswap, sum_const, card_univ, nsmul_eq_mul, mul_one] at he
  linarith only [he]

theorem uniform_cut (c : V → V → ℕ) (hd : ∀ u, c u u = 0) :
    ∃ cut : V → Bool, cutCost c cut ≤
      numberMarked c + (Fintype.card V : ℝ)^2/4 -
        (Fintype.card V : ℝ)/4 - missingPairs c/2 := by
  classical
  let n : ℝ := Fintype.card V
  let E := ∑ w, ∑ x, (edge c w x : ℝ)
  let F (cut : V → Bool) := ∑ w, ∑ x, (edge c w x : ℝ)*(sameSide (cut w) (cut x) : ℝ)
  let N : ℝ := Fintype.card (V → Bool)
  have hn : 0 < N := by
    have : Nonempty (V → Bool) := ⟨fun _ => false⟩
    dsimp only [N]
    exact_mod_cast (Fintype.card_pos (α := V → Bool))
  have happ : 2*(∑ cut : V → Bool, F cut) = N*E := by
    unfold F E
    rw [Finset.sum_comm]
    simp only [mul_sum]
    apply sum_congr rfl
    intro w _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum, ← mul_sum]
    by_cases h : w = x
    · subst x
      simp [edge, hd]
    · calc
        _ = (edge c w x : ℝ)*(2*∑ cut : V → Bool, (sameSide (cut w) (cut x) : ℝ)) := by ring
        _ = _ := by rw [sameSide_sum w x h]; ring
  obtain ⟨cut, _, hcut⟩ := exists_min_image (univ : Finset (V → Bool)) F
    ⟨fun _ => false, mem_univ _⟩
  have hmin : N * F cut ≤ ∑ g, F g := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (fun g (hg : g ∈ (univ : Finset (V → Bool))) => hcut g hg)
  have hb : F cut ≤ E/2 := by
    apply le_of_mul_le_mul_left ?_ hn
    linarith only [hmin, happ]
  have hE : E + 2*missingPairs c = n^2-n := by
    unfold E missingPairs
    have he : (∑ w, ∑ x, (edge c w x : ℝ)) +
        (((univ : Finset (V × V)).filter (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 = 0)).card : ℝ) +
        n = n^2 := by
      have hdiag : n = ∑ u : V, ∑ v : V, if u = v then (1 : ℝ) else 0 := by simp [n]
      have htotal : n^2 = ∑ u : V, ∑ v : V, (1 : ℝ) := by simp [n, pow_two]
      rw [htotal, card_filter]
      push_cast
      rw [hdiag]
      simp only [Fintype.sum_prod_type, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      by_cases hp : a = b
      · subst b
        simp [edge, hd]
      · by_cases hz : c a b = 0 <;> simp [edge, hp, hz]
    linarith only [he]
  refine ⟨cut, ?_⟩
  simp only [cutCost, orderedCost, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    sum_add_distrib, numberMarked]
  change (F cut + _) / 2 ≤ _ + n^2/4-n/4-_
  linarith only [hb, hE]

#print axioms uniform_cut

end RobustNorinSun.FourPositions



