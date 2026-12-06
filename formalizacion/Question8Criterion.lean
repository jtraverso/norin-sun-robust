module

public import ConeTriangleCover

@[expose] public section

open Finset

namespace RobustNorinSun

/-- The ratio in Question 8 ranges over all finite simple graphs. -/
def UniversalTriangleCoefficient (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    c * (triangleTau G 1 : ℝ) ≤ triangleTau G 2

theorem question8_coefficient_one_of_small_independence
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
        (independentCount G : ℝ) / n ≤ ε) :
    IsGreatest {c : ℝ | UniversalTriangleCoefficient c} 1 := by
  refine ⟨?_, ?_⟩
  · intro V _ _ G
    rw [one_mul]
    exact_mod_cast triangleTau_one_le_two G
  · intro c hc
    by_contra! hc₁
    have hcpos : 0 < c := by linarith
    let ε : ℝ := (c-1)/(2*c)
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    obtain ⟨n, hn, G, hG, hα⟩ := hsmall ε hε
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hfree a b d (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d) : False :=
      hG _ (SimpleGraph.is3Clique_triple_iff.2 ⟨hab, had, hbd⟩)
    have hτ := hc (Option (Fin n)) (coneGraph G)
    rw [triangleTau_cone_eq G 1 (by decide) hfree,
      triangleTau_cone_eq G 2 (by decide) hfree, coneTau_one] at hτ
    have hcap : independentCount G ≤ n := by simpa only [Fintype.card_fin] using independentCount_le_card G
    rw [Fintype.card_fin, Nat.cast_sub hcap] at hτ
    have h₂ : (coneTau G 2 : ℝ) ≤ n := by
      exact_mod_cast (coneTau_two_bounds G).2.trans_eq (Fintype.card_fin n)
    have hα' := (div_le_iff₀ hn').1 hα
    have hprod := mul_le_mul_of_nonneg_left hα' hcpos.le
    have hεc : c * ε = (c-1)/2 := by
      dsimp [ε]
      field_simp [hcpos.ne'] <;> ring
    rw [← mul_assoc, hεc] at hprod
    have hstrict := mul_pos (sub_pos.2 hc₁) hn'
    nlinarith only [hτ.trans h₂, hprod, hstrict]

#print axioms question8_coefficient_one_of_small_independence

end RobustNorinSun
