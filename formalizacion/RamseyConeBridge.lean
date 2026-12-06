module

public import ConeRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter Topology

namespace RobustNorinSun

/-- A cofinal family of finite triangle-free graphs with arbitrarily small
positive-order independence ratio is enough for the cone construction. -/
theorem exists_cone_family_of_small_independence
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
        (independentCount G : ℝ) / n ≤ ε) :
    ∃ n : ℕ → ℕ, ∃ G : ∀ k, SimpleGraph (Fin (n k)),
      (∀ k, 0 < n k) ∧ (∀ k, (G k).CliqueFree 3) ∧
      Tendsto (fun k => (coneTau (G k) 2 : ℝ) / coneTau (G k) 1) atTop (𝓝 1) := by
  classical
  have hw (k : ℕ) := h (1 / ((k : ℝ) + 1)) (by positivity)
  choose n hn G hG hα using hw
  refine ⟨n, G, hn, hG, cone_ratio_limit G (by simpa using hn) ?_⟩
  have hto : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop.2 (fun b => (tendsto_atTop.1
      (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop) b).mono
        (fun _ hk => by linarith))
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    convert ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop
      (𝓝 0)).comp hto) using 1 <;> ext k <;> simp [Function.comp_def, one_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun k => by positivity)
  · exact Eventually.of_forall (fun k => by simpa only [Fintype.card_fin] using hα k)

/-- The estimate of Kim's Theorem 1.1 implies the weaker input to the cone
argument. The existence theorem itself remains an explicit hypothesis. -/
theorem small_independence_of_kim_bound
    (h : ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      (independentCount G : ℝ) ≤ 9 * Real.sqrt ((n : ℝ) * Real.log n)) :
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
        (independentCount G : ℝ) / n ≤ ε := by
  rintro ε hε
  obtain ⟨N, hN⟩ := h
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have he := hlog.eventually (gt_mem_nhds (show 0 < (ε / 9)^2 by positivity))
  obtain ⟨n, hsmall, hlarge⟩ :
      ∃ n : ℕ, Real.log n / (n : ℝ) < (ε / 9)^2 ∧ max N 1 ≤ n :=
    (he.and (eventually_ge_atTop (max N 1))).exists
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hlarge)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨G, hG, hbound⟩ := hN n ((le_max_left N 1).trans hlarge)
  refine ⟨n, hn, G, hG, (div_le_iff₀ hn').2 (hbound.trans ?_)⟩
  have hsquare := (div_lt_iff₀ hn').1 hsmall
  have hnorm : (Real.sqrt ((n : ℝ) * Real.log n))^2 = (n : ℝ) * Real.log n :=
    Real.sq_sqrt (mul_nonneg hn'.le (Real.log_nonneg (by exact_mod_cast hn)))
  apply ((sq_lt_sq₀ (by positivity) (by positivity)).1 ?_).le
  calc
    (9 * Real.sqrt ((n : ℝ) * Real.log n))^2 =
        81 * ((n : ℝ) * Real.log n) := by rw [mul_pow, hnorm]; norm_num
    _ < 81 * ((ε / 9)^2 * (n : ℝ) * n) := by
      have hm := mul_lt_mul_of_pos_right hsquare hn'
      nlinarith only [hm]
    _ = (ε * n)^2 := by ring

#print axioms exists_cone_family_of_small_independence
#print axioms small_independence_of_kim_bound

end RobustNorinSun
