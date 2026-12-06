module

public import PositionSupport
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open Finset

namespace RobustNorinSun

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def mapPositions (f : V → W) (p : Positions V) : Positions W :=
  (f p.1, f p.2.1, f p.2.2.1, f p.2.2.2)

theorem mapPositions_injective (f : V → W) (hf : Function.Injective f) :
    Function.Injective (mapPositions f) := by
  rintro ⟨a,b,c,d⟩ ⟨e,g,h,i⟩ hfg
  simp only [mapPositions, Prod.mk.injEq] at hfg ⊢
  exact ⟨hf hfg.1, hf hfg.2.1, hf hfg.2.2.1, hf hfg.2.2.2⟩

theorem support_mapPositions (f : V → W) (p : Positions V) :
    positionSupport (mapPositions f p) = (positionSupport p).image f := by
  rcases p with ⟨a,b,c,d⟩
  simp [positionSupport, mapPositions]

theorem image_supportFiber [Fintype W] (s : Finset W) (f : Fin s.card → W)
    (hf : Function.Injective f) (hs : (univ : Finset (Fin s.card)).image f = s) :
    ((univ : Finset (Positions (Fin s.card))).filter
      (fun p => positionSupport p = univ)).image (mapPositions f) =
    (univ : Finset (Positions W)).filter (fun p => positionSupport p = s) := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [support_mapPositions, (mem_filter.mp hq).2, hs]⟩
  · intro hp
    have hP : positionSupport p = s := (mem_filter.mp hp).2
    obtain ⟨a,b,c,d⟩ := p
    have pre (x : W) (hx : x ∈ s) : ∃ i : Fin s.card, f i = x := by
      rw [← hs] at hx
      obtain ⟨i, _, he⟩ := mem_image.mp hx
      exact ⟨i, he⟩
    obtain ⟨ia, ha⟩ := pre a (by rw [← hP]; simp [positionSupport])
    obtain ⟨ib, hb⟩ := pre b (by rw [← hP]; simp [positionSupport])
    obtain ⟨ic, hc⟩ := pre c (by rw [← hP]; simp [positionSupport])
    obtain ⟨id, hd⟩ := pre d (by rw [← hP]; simp [positionSupport])
    let q : Positions (Fin s.card) := (ia,ib,ic,id)
    have hq : mapPositions f q = (a,b,c,d) := by simp [q,mapPositions,ha,hb,hc,hd]
    refine mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, ?_⟩, hq⟩
    apply (Finset.image_injective hf)
    rw [← support_mapPositions, hq, hP, hs]

/-- A labeling of the support transports the tuple sum without multiplicities,
including tuples with several equal positions. -/
theorem sum_supportFiber [Fintype W] (s : Finset W) (f : Fin s.card → W)
    (hf : Function.Injective f) (hs : (univ : Finset (Fin s.card)).image f = s)
    (g : Positions W → ℤ) :
    (∑ p ∈ (univ : Finset (Positions W)).filter (fun p => positionSupport p = s), g p) =
    ∑ q ∈ (univ : Finset (Positions (Fin s.card))).filter
      (fun q => positionSupport q = univ), g (mapPositions f q) := by
  rw [← image_supportFiber s f hf hs]
  exact sum_image fun a _ b _ h => mapPositions_injective f hf h

#print axioms image_supportFiber
#print axioms sum_supportFiber

end RobustNorinSun
