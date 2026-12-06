module

public import FourPositionCertificate
public import PositionSupport
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset

namespace RobustNorinSun.FourPositions

/-- Ternary digits are stored in lexicographic order on pairs of labels. -/
def encode (n : ℕ) (c : ℕ → ℕ → Fin 3) : ℕ :=
  if n ≤ 1 then 0 else if n = 2 then c 0 1 else if n = 3 then
    (c 0 1 : ℕ) + 3*(c 0 2 : ℕ) + 9*(c 1 2 : ℕ)
  else
    (c 0 1 : ℕ) + 3*(c 0 2 : ℕ) + 9*(c 0 3 : ℕ) + 27*(c 1 2 : ℕ) +
      81*(c 1 3 : ℕ) + 243*(c 2 3 : ℕ)

theorem encode_lt (n : ℕ) (hn : n ≤ 4) (c : ℕ → ℕ → Fin 3) :
    encode n c < 3 ^ (n * (n - 1) / 2) := by
  have h₁ := (c 0 1).isLt
  have h₂ := (c 0 2).isLt
  have h₃ := (c 0 3).isLt
  have h₄ := (c 1 2).isLt
  have h₅ := (c 1 3).isLt
  have h₆ := (c 2 3).isLt
  interval_cases n <;> norm_num [encode] <;> omega

theorem decode_encode (n : ℕ) (hn : n ≤ 4) (c : ℕ → ℕ → Fin 3)
    (hs : ∀ u v, c u v = c v u) (hd : ∀ u, c u u = 0)
    (u v : ℕ) (hu : u < n) (hv : v < n) :
    ternaryColor n (encode n c) u v = c u v := by
  have h₁ := (c 0 1).isLt
  have h₂ := (c 0 2).isLt
  have h₃ := (c 0 3).isLt
  have h₄ := (c 1 2).isLt
  have h₅ := (c 1 3).isLt
  have h₆ := (c 2 3).isLt
  have s₁ := hs 1 0
  have s₂ := hs 2 0
  have s₃ := hs 3 0
  have s₄ := hs 2 1
  have s₅ := hs 3 1
  have s₆ := hs 3 2
  interval_cases n <;> interval_cases u <;> interval_cases v <;>
    norm_num [ternaryColor, encode, min_def, max_def, hd, s₁,s₂,s₃,s₄,s₅,s₆] <;> omega

def labelPositions {n : ℕ} (p : Positions (Fin n)) : Quad :=
  (p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.val)

theorem labelPositions_injective (n : ℕ) :
    Function.Injective (@labelPositions n) := by
  intro p q h
  rcases p with ⟨a,b,c,d⟩
  rcases q with ⟨e,f,g,i⟩
  simp only [labelPositions, Prod.mk.injEq] at h ⊢
  exact ⟨Fin.ext h.1, Fin.ext h.2.1, Fin.ext h.2.2.1, Fin.ext h.2.2.2⟩

def fullSupport (n : ℕ) : Finset (Positions (Fin n)) :=
  univ.filter fun p => positionSupport p = univ

theorem supportTable_finset (n : Fin 5) :
    (fullSupport n.val).image labelPositions = (supportTable n.val).toFinset := by
  fin_cases n <;> decide

theorem supportTable_nodup (n : Fin 5) : (supportTable n.val).Nodup := by
  fin_cases n <;> decide

theorem sum_supportTable (n : Fin 5) (f : Quad → ℤ) :
    (∑ p ∈ fullSupport n.val, f (labelPositions p)) = ((supportTable n.val).map f).sum := by
  rw [← Finset.sum_image (fun p _ q _ h => labelPositions_injective _ h),
    supportTable_finset]
  exact List.sum_toFinset f (supportTable_nodup n)

def padColor {n : ℕ} (c : Fin n → Fin n → Fin 3) (u v : ℕ) : Fin 3 :=
  if hu : u < n then if hv : v < n then c ⟨u,hu⟩ ⟨v,hv⟩ else 0 else 0

theorem padColor_symm {n : ℕ} (c : Fin n → Fin n → Fin 3)
    (hs : ∀ u v, c u v = c v u) (u v : ℕ) :
    padColor c u v = padColor c v u := by
  by_cases hu : u < n <;> by_cases hv : v < n <;> simp [padColor, hu, hv, hs]

theorem padColor_diag {n : ℕ} (c : Fin n → Fin n → Fin 3)
    (hd : ∀ u, c u u = 0) (u : ℕ) : padColor c u u = 0 := by
  by_cases hu : u < n <;> simp [padColor, hu, hd]

theorem code_agrees {n : ℕ} (hn : n ≤ 4) (c : Fin n → Fin n → Fin 3)
    (hs : ∀ u v, c u v = c v u) (hd : ∀ u, c u u = 0) (u v : Fin n) :
    ternaryColor n (encode n (padColor c)) u.val v.val = c u v := by
  simpa [padColor, u.isLt, v.isLt] using
    decode_encode n hn (padColor c) (padColor_symm c hs) (padColor_diag c hd)
      u.val v.val u.isLt v.isLt

def colorVal {V : Type*} (c : V → V → Fin 3) (u v : V) : ℕ := c u v

private theorem boolAndParts {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

/-- Both inequalities are available on every relabelled finite support.
The second uses absence of a triangle with three marked edges. -/
theorem inequalities_on_Fin {n : ℕ} (hn : n ≤ 4) (c : Fin n → Fin n → Fin 3)
    (hs : ∀ u v, c u v = c v u) (hd : ∀ u, c u u = 0)
    (ht : ∀ u v w, c u v = 2 → c u w = 2 → c v w ≠ 2) :
    (∑ p ∈ fullSupport n, score (colorVal c) p) ≤ 4 * ∑ p ∈ fullSupport n, wedge (colorVal c) p ∧
    (∑ p ∈ fullSupport n, score (colorVal c) p) ≤ 4 * ∑ p ∈ fullSupport n, weightedWedge (colorVal c) p := by
  let code := encode n (padColor c)
  let col := ternaryColor n code
  have hcol (u v : Fin n) : col u.val v.val = (c u v : ℕ) :=
    code_agrees hn c hs hd u v
  have hno : isolatedMarkedTriangle n col = false := by
    cases hh : isolatedMarkedTriangle n col
    · rfl
    exfalso
    unfold isolatedMarkedTriangle at hh
    obtain ⟨hsize, hex⟩ := boolAndParts hh
    have hs4 : n = 4 := beq_iff_eq.mp hsize
    subst n
    obtain ⟨x, hxM, hxall⟩ := List.any_eq_true.mp hex
    have hx := List.mem_range.mp hxM
    have hxall' := List.all_eq_true.mp hxall
    have pair (v w : ℕ) (hv : v < 4) (hw : w < 4)
        (h₁ : x ≠ v) (h₂ : x ≠ w) (h₃ : v ≠ w) : col v w = 2 := by
      have hwAll := (boolAndParts (hxall' v (List.mem_range.mpr hv))).2
      have h := List.all_eq_true.mp hwAll w (List.mem_range.mpr hw)
      simpa [h₁,h₂,h₃] using h
    have impossible (u v w : Fin 4) (h₁ : col u.val v.val = 2)
        (h₂ : col u.val w.val = 2) (h₃ : col v.val w.val = 2) : False := by
      rw [hcol] at h₁ h₂ h₃
      exact ht u v w (Fin.ext h₁) (Fin.ext h₂) (Fin.ext h₃)
    interval_cases x
    · exact impossible 1 2 3 (pair 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
        (pair 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
        (pair 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact impossible 0 2 3 (pair 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
        (pair 0 3 (by decide) (by decide) (by decide) (by decide) (by decide))
        (pair 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact impossible 0 1 3 (pair 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
        (pair 0 3 (by decide) (by decide) (by decide) (by decide) (by decide))
        (pair 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact impossible 0 1 2 (pair 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
        (pair 0 2 (by decide) (by decide) (by decide) (by decide) (by decide))
        (pair 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  have hc := certificate_complete n code hn (encode_lt n hn _)
  have hcolors : (fun u v : Fin n => col u.val v.val) = colorVal c := funext fun u => funext (hcol u)
  have hsco (p : Positions (Fin n)) : score col (labelPositions p) = score (colorVal c) p := by
    rw [← hcolors]
    rcases p with ⟨a,b,d,e⟩
    rfl
  have hwed (p : Positions (Fin n)) : wedge col (labelPositions p) = wedge (colorVal c) p := by
    rw [← hcolors]
    rcases p with ⟨a,b,d,e⟩
    rfl
  have hweighted (p : Positions (Fin n)) : weightedWedge col (labelPositions p) = weightedWedge (colorVal c) p := by
    rw [← hcolors]
    rcases p with ⟨a,b,d,e⟩
    rfl
  let k : Fin 5 := ⟨n, by omega⟩
  have h₁ := sum_supportTable k (score col)
  have h₂ := sum_supportTable k (wedge col)
  have h₃ := sum_supportTable k (weightedWedge col)
  change (∑ p ∈ fullSupport n, score col (labelPositions p)) = _ at h₁
  change (∑ p ∈ fullSupport n, wedge col (labelPositions p)) = _ at h₂
  change (∑ p ∈ fullSupport n, weightedWedge col (labelPositions p)) = _ at h₃
  simp only [hsco] at h₁
  simp only [hwed] at h₂
  simp only [hweighted] at h₃
  rw [h₁,h₂,h₃]
  change ((decide (((supportTable n).map (score col)).sum ≤
       4*((supportTable n).map (wedge col)).sum)) &&
     (decide (((supportTable n).map (score col)).sum ≤
       4*((supportTable n).map (weightedWedge col)).sum +
       (if isolatedMarkedTriangle n col then 12 else 0)))) = true at hc
  have hc' := boolAndParts hc
  have ha := of_decide_eq_true hc'.1
  have hb := of_decide_eq_true hc'.2
  change ((supportTable n).map (score col)).sum ≤
    4*((supportTable n).map (weightedWedge col)).sum +
      (if isolatedMarkedTriangle n col then 12 else 0) at hb
  exact ⟨ha, by simpa [hno] using hb⟩

#print axioms inequalities_on_Fin
#print axioms decode_encode
#print axioms sum_supportTable

end RobustNorinSun.FourPositions
