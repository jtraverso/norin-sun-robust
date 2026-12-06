module

public import RobustNorinSunSqrt

@[expose] public section

open Finset
open scoped Sym2
namespace RobustNorinSunSubmission
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {E : Type*} [DecidableEq E]

def internalGraph (G : SimpleGraph V) (cut : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ cut x = cut y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

def conflictsAt (G S : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel S.Adj]
    (u v : V) : ℕ :=
  ((univ : Finset V).filter (fun w => S.Adj u w ∧ G.Adj v w)).card +
    ((univ : Finset V).filter (fun w => S.Adj v w ∧ G.Adj u w)).card

def conflictAt (R : E → E → Bool) (x y : E) : ℕ := if R x y then 1 else 0

def degree (R : E → E → Bool) (s : Finset E) (x : E) : ℕ :=
  ∑ y ∈ s, conflictAt R x y

/-- Each unordered conflict is counted twice. -/
def orderedConflicts (R : E → E → Bool) (s : Finset E) : ℕ :=
  ∑ x ∈ s, degree R s x

noncomputable def edgeConflict (G : SimpleGraph V) (e f : Sym2 V) : Bool :=
  @decide (∃ x y z : V, e = s(x,y) ∧ f = s(x,z) ∧ G.Adj y z) (Classical.propDecidable _)

noncomputable def numConflicts (G S : SimpleGraph V) [DecidableRel S.Adj] : ℝ :=
  (orderedConflicts (edgeConflict G) S.edgeFinset : ℝ)/2

noncomputable def cutConstant : ℝ := (13 + Real.sqrt 133) / 32

theorem robust_cut (G S : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel S.Adj] (hSG : S ≤ G) (t : ℝ) (ht : 0 ≤ t)
    (hconf : ∀ u v, S.Adj u v → (conflictsAt G S u v : ℝ) ≤ t) :
    ∃ cut : V → Bool, (Nat.card S.edgeSet : ℝ) + Nat.card (internalGraph G cut).edgeSet ≤
      (Fintype.card V : ℝ)^2/4 + min
        (cutConstant * Fintype.card V * t)
        (2*Real.sqrt (cutConstant * Fintype.card V * numConflicts G S)) :=
  RobustNorinSun.exists_cut_robust_min G S hSG t ht hconf

#print axioms robust_cut
end RobustNorinSunSubmission
