module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace RobustNorinSun.FourPositions

/-- The three pair colors are absent, ordinary and marked. -/
def ternaryColor (n code u v : ℕ) : ℕ :=
  if u = v then 0
  else
    let a := min u v
    let b := max u v
    let i := if a = 0 then b - 1 else if a = 1 then (if n ≤ 3 then 2 else b + 1) else 5
    code / 3^i % 3

abbrev QuadOn (V : Type*) := V × V × V × V
abbrev Quad := QuadOn ℕ

def ontoQuads (n : ℕ) : List Quad :=
  let vs := List.range n
  vs.flatMap fun u => vs.flatMap fun v => vs.flatMap fun w => vs.filterMap fun x =>
    if vs.all (fun z => z == u || z == v || z == w || z == x)
    then some (u,v,w,x) else none


/-- The four small support tables used by the certificate checker. -/
def supportTable : ℕ → List Quad
  | 1 => [(0,0,0,0)]
  | 2 => [(0,0,0,1), (0,0,1,0), (0,0,1,1), (0,1,0,0), (0,1,0,1), (0,1,1,0), (0,1,1,1), (1,0,0,0), (1,0,0,1), (1,0,1,0), (1,0,1,1), (1,1,0,0), (1,1,0,1), (1,1,1,0)]
  | 3 => [(0,0,1,2), (0,0,2,1), (0,1,0,2), (0,1,1,2), (0,1,2,0), (0,1,2,1), (0,1,2,2), (0,2,0,1), (0,2,1,0), (0,2,1,1), (0,2,1,2), (0,2,2,1), (1,0,0,2), (1,0,1,2), (1,0,2,0), (1,0,2,1), (1,0,2,2), (1,1,0,2), (1,1,2,0), (1,2,0,0), (1,2,0,1), (1,2,0,2), (1,2,1,0), (1,2,2,0), (2,0,0,1), (2,0,1,0), (2,0,1,1), (2,0,1,2), (2,0,2,1), (2,1,0,0), (2,1,0,1), (2,1,0,2), (2,1,1,0), (2,1,2,0), (2,2,0,1), (2,2,1,0)]
  | 4 => [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1), (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0), (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0), (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]
  | _ => []

theorem supportTable_correct (n : Fin 5) : supportTable n.val = ontoQuads n.val := by
  fin_cases n <;> decide

def mark {V : Type*} (color : V → V → ℕ) (x y : V) : ℤ := if color x y = 2 then 1 else 0
def edge {V : Type*} (color : V → V → ℕ) (x y : V) : ℤ := if color x y = 0 then 0 else 1
def side {V : Type*} (color : V → V → ℕ) (u v x : V) : ℤ :=
  if color u x = 2 then 1 else if color v x = 2 then -1 else 0

/-- Contribution to the left side, including the two expanded squares. -/
def score {V : Type*} (color : V → V → ℕ) (p : QuadOn V) : ℤ :=
  let (u,v,w,x) := p
  let m := mark color
  let e := edge color
  let a := side color u v w
  let b := side color u v x
  let f y := m u y * (1 - e v y) - m v y * (1 - e u y)
  m u v * (
    (if a = b ∧ a ≠ 0 then 2 * e w x else 0) +
    (if a ≠ 0 ∧ b = 0 then 2 * e w x + 4 * m w x else 0) +
    (if a ≠ 0 ∧ b ≠ 0 then 2 * m w x else 0) +
    (if a = 0 ∧ b = 0 then 1 else 0) - 1 +
    (m u w - m v w) * (m u x - m v x)) +
    2 * (1 - m u v) * f w * f x

def wedge {V : Type*} (color : V → V → ℕ) (p : QuadOn V) : ℤ :=
  let (u,v,w,_) := p
  mark color u v * mark color u w * edge color v w

def weightedWedge {V : Type*} (color : V → V → ℕ) (p : QuadOn V) : ℤ :=
  let (u,v,w,x) := p
  wedge color p * (mark color u x + mark color v x + mark color w x)

/-- On a four-vertex support, the only exceptional pattern is an ordinary
isolated vertex and a triangle all of whose edges are marked. -/
def isolatedMarkedTriangle (n : ℕ) (color : ℕ → ℕ → ℕ) : Bool :=
  n == 4 && (List.range n).any fun u =>
    (List.range n).all fun v => (color u v == 0) &&
      (List.range n).all fun w => u == v || u == w || v == w || color v w == 2

def certificate (n code : ℕ) : Bool :=
  let color := ternaryColor n code
  let ps := supportTable n
  let lhs := (ps.map (score color)).sum
  let extra : ℤ := if isolatedMarkedTriangle n color then 12 else 0
  decide (lhs ≤ 4 * (ps.map (wedge color)).sum) &&
    decide (lhs ≤ 4 * (ps.map (weightedWedge color)).sum + extra)

theorem smallCertificates (n : Fin 4) :
    (List.range (3 ^ (n.val * (n.val - 1) / 2))).all (certificate n.val) = true := by
  fin_cases n <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem certificatesFour (high : Fin 27) :
    (List.range 27).all (fun low => certificate 4 (27 * high.val + low)) = true := by
  fin_cases high <;> decide

theorem certificate_complete (n code : ℕ) (hn : n ≤ 4)
    (hc : code < 3 ^ (n * (n - 1) / 2)) : certificate n code = true := by
  by_cases h : n = 4
  · subst n
    have hc' : code < 729 := hc
    let hi : Fin 27 := ⟨code / 27, by omega⟩
    have hz := List.all_eq_true.mp (certificatesFour hi) (code % 27) (List.mem_range.mpr (by omega))
    simpa only [hi, Nat.div_add_mod] using hz
  · exact List.all_eq_true.mp (smallCertificates ⟨n, by omega⟩) code (List.mem_range.mpr hc)

#print axioms supportTable_correct
#print axioms smallCertificates
#print axioms certificatesFour
#print axioms certificate_complete

end RobustNorinSun.FourPositions
