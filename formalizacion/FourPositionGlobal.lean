module

public import FourPositionTransport
public import SupportRelabeling

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

/-- Transfer both local inequalities to the sum on any finite colored graph.
The second applies to markings with no fully marked triangle. -/
theorem inequalities_on_graph {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → Fin 3) (hs : ∀ u v, c u v = c v u) (hd : ∀ u, c u u = 0)
    (ht : ∀ u v w, c u v = 2 → c u w = 2 → c v w ≠ 2) :
    (∑ p : Positions V, score (colorVal c) p) ≤
      4 * ∑ p : Positions V, wedge (colorVal c) p ∧
    (∑ p : Positions V, score (colorVal c) p) ≤
      4 * ∑ p : Positions V, weightedWedge (colorVal c) p := by
  classical
  have onFiber (s : Finset V) (hcard : s.card ≤ 4) :
      let fiber := (univ : Finset (Positions V)).filter (fun p => positionSupport p = s)
      (∑ p ∈ fiber, score (colorVal c) p) ≤ 4 * ∑ p ∈ fiber, wedge (colorVal c) p ∧
      (∑ p ∈ fiber, score (colorVal c) p) ≤ 4 * ∑ p ∈ fiber, weightedWedge (colorVal c) p := by
    let f (i : Fin s.card) : V := (s.equivFin.symm i).val
    have hfi : Function.Injective f :=
      fun _ _ h => s.equivFin.symm.injective (Subtype.ext h)
    have hf : (univ : Finset (Fin s.card)).image f = s := by
      ext v
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).property
      · intro hv
        exact ⟨s.equivFin ⟨v,hv⟩, by simp [f]⟩
    let c' (i j : Fin s.card) : Fin 3 := c (f i) (f j)
    have hh := inequalities_on_Fin hcard c'
      (fun u v => hs (f u) (f v)) (fun u => hd (f u))
      (fun u v w => ht (f u) (f v) (f w))
    dsimp only
    rw [sum_supportFiber s f hfi hf (score (colorVal c)),
      sum_supportFiber s f hfi hf (wedge (colorVal c)),
      sum_supportFiber s f hfi hf (weightedWedge (colorVal c))]
    exact hh
  constructor
  · rw [mul_sum]
    apply position_sum_le_of_fibers
    intro s hc
    simpa only [mul_sum] using (onFiber s hc).1
  · rw [mul_sum]
    apply position_sum_le_of_fibers
    intro s hc
    simpa only [mul_sum] using (onFiber s hc).2

#print axioms inequalities_on_graph

end RobustNorinSun.FourPositions
