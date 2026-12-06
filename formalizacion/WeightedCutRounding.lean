module

public import RobustNorinSunSqrt

@[expose] public section

open Finset

namespace RobustNorinSun

variable {V : Type*} [Fintype V]

/-- Probability that independent Bernoulli sides with parameters p and q agree. -/
def sameProbability (p q : ℝ) : ℝ := p*q + (1-p)*(1-q)

noncomputable def mixedCutCost (e : V → V → ℝ) (p : V → ℝ) : ℝ :=
  ∑ u, ∑ v, e u v * sameProbability (p u) (p v)

/-- A multilinear cut objective is affine in one coordinate when loops have
weight zero. -/
theorem mixedCutCost_update [DecidableEq V] (e : V → V → ℝ) (he : ∀ x, e x x = 0)
    (p : V → ℝ) (x : V) :
    mixedCutCost e p =
      (1-p x)*mixedCutCost e (Function.update p x 0) +
      p x*mixedCutCost e (Function.update p x 1) := by
  classical
  unfold mixedCutCost
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases hu : u = x <;> by_cases hv : v = x
  · subst u
    subst v
    simp [he]
  · subst u
    simp [sameProbability, Function.update_of_ne hv]
    ring
  · subst v
    simp [sameProbability, Function.update_of_ne hu]
    ring
  · simp [Function.update_of_ne hu, Function.update_of_ne hv]
    ring

/-- Rounding one fraction at a time yields an ordinary cut of no higher cost. -/
theorem round_mixedCutCost (e : V → V → ℝ) (he : ∀ x, e x x = 0)
    (p : V → ℝ) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ cut : V → Bool,
      (∑ u, ∑ v, e u v * (sameSide (cut u) (cut v) : ℝ)) ≤ mixedCutCost e p := by
  classical
  have aux (s : Finset V) : ∀ p : V → ℝ, (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) →
      ∃ q : V → ℝ, (∀ x ∈ s, q x = 0 ∨ q x = 1) ∧
        (∀ x ∉ s, q x = p x) ∧ mixedCutCost e q ≤ mixedCutCost e p := by
    induction s using Finset.induction_on with
    | empty =>
      intro p _
      exact ⟨p, by simp, by simp, le_rfl⟩
    | insert x s hx ih =>
      intro p hp
      have hxval : 0 ≤ p x ∧ p x ≤ 1 := hp x
      have h := mixedCutCost_update e he p x
      have hchoice : ∃ a : ℝ, (a = 0 ∨ a = 1) ∧
          mixedCutCost e (Function.update p x a) ≤ mixedCutCost e p := by
        by_cases h0 : mixedCutCost e (Function.update p x 0) ≤ mixedCutCost e p
        · exact ⟨0, Or.inl rfl, h0⟩
        · refine ⟨1, Or.inr rfl, ?_⟩
          by_contra! h1
          have h₀ := mul_nonneg (sub_nonneg.mpr hxval.2)
            (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h0)))
          by_cases hp0 : p x = 0
          · have heq : mixedCutCost e p = mixedCutCost e (Function.update p x 0) := by
              simpa [hp0] using h
            exact (lt_of_not_ge h0).ne heq
          · have hpos : 0 < p x := lt_of_le_of_ne hxval.1 (Ne.symm hp0)
            have h₁ := mul_pos hpos (sub_pos.mpr h1)
            nlinarith only [h, h₀, h₁]
      obtain ⟨a, ha, hle⟩ := hchoice
      have hap : a ∈ Set.Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> simp
      obtain ⟨q, hqs, hqr, hq⟩ := ih (Function.update p x a) (by
        intro v
        by_cases hv : v = x
        · subst v
          simpa using hap
        · simpa [Function.update_of_ne hv] using hp v)
      refine ⟨q, ?_, ?_, hq.trans hle⟩
      · intro v hv
        rcases mem_insert.mp hv with hv | hv
        · subst v
          rw [hqr x hx, Function.update_self]
          exact ha
        · exact hqs v hv
      · intro v hv
        have hvs : v ∉ s := fun h => hv (mem_insert_of_mem h)
        have hvx : v ≠ x := fun h => hv (h ▸ mem_insert_self _ _)
        rw [hqr v hvs, Function.update_of_ne hvx]
  obtain ⟨q,hq,_,hcost⟩ := aux univ p hp
  let cut (x : V) := decide (q x = 1)
  have hh (u v : V) : (sameSide (cut u) (cut v) : ℝ) = sameProbability (q u) (q v) := by
    rcases hq u (mem_univ _) with hu | hu <;> rcases hq v (mem_univ _) with hv | hv <;>
      norm_num [cut, sameProbability, sameSide, hu, hv]
  exact ⟨cut, by simpa only [hh, mixedCutCost] using hcost⟩

#print axioms round_mixedCutCost

end RobustNorinSun


