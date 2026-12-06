module

public import WedgeAndPrice
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set Finset

namespace RobustNorinSun.Threshold

noncomputable def law : Measure ℝ := volume.restrict (Ioc 0 (1/3))

instance : IsFiniteMeasure law := by
  unfold law
  infer_instance

noncomputable def average (f : ℝ → ℝ) : ℝ := 3 * ∫ a, f a ∂law

theorem average_const (x : ℝ) : average (fun _ => x) = x := by
  unfold average law
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1/3)]
  simp [smul_eq_mul]

theorem average_congr {f g : ℝ → ℝ} (h : ∀ a ∈ Ioc (0 : ℝ) (1/3), f a = g a) :
    average f = average g := by
  unfold average law
  rw [setIntegral_congr_fun measurableSet_Ioc h]

theorem integrable_congr {f g : ℝ → ℝ} (hg : Integrable g law)
    (h : ∀ a ∈ Ioc (0 : ℝ) (1/3), f a = g a) : Integrable f law :=
  hg.congr (show g =ᵐ[law] f from (ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall (fun a ha => (h a ha).symm)))

theorem average_add {f g : ℝ → ℝ} (hf : Integrable f law) (hg : Integrable g law) :
    average (fun x => f x + g x) = average f + average g := by
  unfold average
  rw [integral_add hf hg]
  ring

theorem average_sub {f g : ℝ → ℝ} (hf : Integrable f law) (hg : Integrable g law) :
    average (fun x => f x - g x) = average f - average g := by
  unfold average
  rw [integral_sub hf hg]
  ring

theorem average_mul (k : ℝ) (f : ℝ → ℝ) :
    average (fun x => k*f x) = k*average f := by
  unfold average
  rw [integral_const_mul]
  ring

theorem average_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) law) :
    average (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, average (f i) := by
  unfold average
  rw [integral_finsetSum s hf, mul_sum]

theorem average_mono {f g : ℝ → ℝ} (hf : Integrable f law) (hg : Integrable g law)
    (h : ∀ a ∈ Ioc (0 : ℝ) (1/3), f a ≤ g a) : average f ≤ average g := by
  exact mul_le_mul_of_nonneg_left
    (integral_mono_ae hf hg ((ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall h))) (by norm_num)

noncomputable def event (l r a : ℝ) : ℝ :=
  (Ioc l r).indicator (fun _ => (1 : ℝ)) a

theorem integrable_event (l r : ℝ) : Integrable (event l r) law :=
  (integrable_const _).indicator measurableSet_Ioc

theorem average_event (l r : ℝ) (hl : 0 ≤ l) (hr : r ≤ 1/3) :
    average (event l r) = 3*max (r-l) 0 := by
  unfold average event law
  have hs : Ioc l r ⊆ Ioc (0 : ℝ) (1/3) :=
    fun _ hx => ⟨hl.trans_lt hx.1, hx.2.trans hr⟩
  rw [integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr hs, Real.volume_real_Ioc]
  simp

noncomputable def deleted (z a : ℝ) : ℝ := if 1-2*a < z then 1 else 0
noncomputable def marked (z a : ℝ) : ℝ := if z < a then 1 else 0

theorem integrable_deleted (z : ℝ) : Integrable (deleted z) law := by
  apply integrable_congr (integrable_event ((1-z)/2) (1/3))
  intro a ha
  have hs : a ∈ Ioc ((1-z)/2) (1/3) ↔ 1-2*a < z := by
    simp only [Set.mem_Ioc, ha.2, and_true]
    constructor <;> intro hh <;> linarith
  simp only [deleted, event, Set.indicator_apply, hs]

theorem integrable_marked (z : ℝ) : Integrable (marked z) law := by
  apply integrable_congr (integrable_event z (1/3))
  intro a ha
  simp only [marked, event, Set.indicator_apply, Set.mem_Ioc, ha.2, and_true]

theorem average_deleted (z : ℝ) (hz : z ≤ 1) :
    average (deleted z) = (max (3*z-1) 0)/2 := by
  have h := average_event ((1-z)/2) (1/3) (by linarith) le_rfl
  trans average (event ((1-z)/2) (1/3))
  · apply average_congr
    intro a ha
    have hs : a ∈ Ioc ((1-z)/2) (1/3) ↔ 1-2*a < z := by
      simp only [Set.mem_Ioc, ha.2, and_true]
      constructor <;> intro hh <;> linarith
    simp only [deleted, event, Set.indicator_apply, hs]
  · rw [h]
    by_cases hp : 0 ≤ 3*z-1
    · rw [max_eq_left hp, max_eq_left (by linarith : 0 ≤ 1/3- (1-z)/2)]
      ring
    · rw [max_eq_right (le_of_not_ge hp), max_eq_right (by linarith : 1/3- (1-z)/2 ≤ 0)]
      ring

theorem average_marked (z : ℝ) (hz : 0 ≤ z) :
    average (marked z) = 1-3*z+max (3*z-1) 0 := by
  calc
    _ = average (event z (1/3)) := average_congr (fun a ha => by simp only [marked, event, Set.indicator_apply, Set.mem_Ioc, ha.2, and_true])
    _ = _ := by
      rw [average_event _ _ hz le_rfl]
      by_cases hp : 0 ≤ 3*z-1
      · rw [max_eq_left hp, max_eq_right (by linarith : 1/3-z ≤ 0)]
        ring
      · rw [max_eq_right (le_of_not_ge hp), max_eq_left (by linarith : 0 ≤ 1/3-z)]
        ring

noncomputable def wedge (x y z a : ℝ) : ℝ :=
  if x < a ∧ y < a ∧ z ≤ 1-2*a then 1 else 0

private theorem wedge_event (x y z a : ℝ) (ha : a ∈ Ioc (0 : ℝ) (1/3)) :
    wedge x y z a = event (max x y) (min (1/3) ((1-z)/2)) a := by
  have hs : z ≤ 1-2*a ↔ a ≤ (1-z)/2 := ⟨fun h => by linarith, fun h => by linarith⟩
  simp only [wedge, event, Set.indicator_apply, Set.mem_Ioc, max_lt_iff, le_min_iff, hs, ha.2, true_and, and_assoc]

theorem integrable_wedge (x y z : ℝ) : Integrable (wedge x y z) law :=
  integrable_congr (integrable_event (max x y) (min (1/3) ((1-z)/2))) (wedge_event x y z)

theorem average_wedge (x y z u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : 1 ≤ x+y+z+u) : average (wedge x y z) ≤ 3*u/2 := by
  rw [average_congr (wedge_event x y z)]
  rw [average_event _ _ (hx.trans (le_max_left ..)) (min_le_left ..)]
  have hlen := cappedConflict_length (max x y) z u hu
    (by linarith only [h, le_max_left x y, le_max_right x y])
  rw [max_eq_right (hx.trans (le_max_left ..)), max_comm] at hlen
  linarith only [hlen]

#print axioms average_deleted
#print axioms average_marked
#print axioms average_wedge

end RobustNorinSun.Threshold



