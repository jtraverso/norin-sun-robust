module

public import ConeRatio
public import Erdos134

@[expose] public section

open Filter Topology

namespace RobustNorinSun

private theorem independentCount_le_indepNum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : independentCount G ≤ G.indepNum := by
  classical
  unfold independentCount
  exact Finset.sup_le (fun s hs => (Finset.mem_filter.mp hs).2.card_le_indepNum)

/-- The triangle-free input to Question 8, via the sparse-independence
intermediate in the checked Alon formalization of Aristotle and Boris Alexeev. -/
theorem exists_triangleFree_small_independence (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      (independentCount G : ℝ) / n ≤ ε := by
  classical
  let c : ℝ := min (1/10) (ε/5)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc₀ : c ≤ 1/10 := min_le_left _ _
  have hcε : 5*c ≤ ε := by
    change 5 * min (1/10) (ε/5) ≤ ε
    linarith [min_le_right (1/10 : ℝ) (ε/5)]
  have hlog : Tendsto
      (fun n : ℕ => 2 * ((Real.log n) ^ (1/3 : ℝ) / (n : ℝ) ^ (1/6 : ℝ)))
      atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop (1/3 : ℝ)
      (by norm_num : 0 < (1/6 : ℝ))).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    convert h using 1 <;> ext n <;> simp [Function.comp_def]
  have hsqrt : Tendsto (fun n : ℕ => c * (n : ℝ) ^ (1/2 : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc
      ((tendsto_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).comp tendsto_natCast_atTop_atTop)
  have hnprod : Tendsto (fun n : ℕ => 5 * c * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have hgood := (hlog.eventually (gt_mem_nhds hc)).and
    ((hsqrt.eventually_ge_atTop 4).and ((hnprod.eventually_ge_atTop 1).and
      (eventually_ge_atTop (1000 : ℕ))))
  obtain ⟨n, hlogn, hsqrtn, hprodn, hn⟩ := hgood.exists
  have hpos : 0 < n := by omega
  let base : SimpleGraph (Fin n) := ⊥
  have hbfree : base.CliqueFree 3 := SimpleGraph.cliqueFree_bot (by decide)
  have hbdeg (v : Fin n) : (base.degree v : ℝ) ≤ c * Real.sqrt n := by
    have hz : base.degree v = 0 := SimpleGraph.bot_degree v
    rw [hz, Nat.cast_zero]
    positivity
  have hslow : 4 ≤ c * Real.sqrt n := by simpa [Real.sqrt_eq_rpow] using hsqrtn
  have hclow : 2 * (Real.log n) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ) ≤ c := by
    rw [mul_div_assoc]
    exact hlogn.le
  obtain ⟨G, _, hG, hα⟩ := Erdos134.exists_Gm_bounded_indep base n c
    (Fintype.card_fin n) hn hc hc₀ hslow hclow hbdeg hbfree
    (Erdos134.binom_entropy_bound n c hc hprodn hc₀)
  refine ⟨n, hpos, G, hG, (div_le_iff₀ (by exact_mod_cast hpos)).2 ?_⟩
  exact ((Nat.cast_le.mpr (independentCount_le_indepNum G)).trans hα).trans
    (mul_le_mul_of_nonneg_right hcε (Nat.cast_nonneg n))

#print axioms exists_triangleFree_small_independence

end RobustNorinSun
