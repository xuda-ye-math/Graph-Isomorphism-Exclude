module

public import Isomorphism.LogSquared.FrameRAM.CoreCandidate

@[expose] public section

/-! # Restore the complete answer from any admissible supplement -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.FiniteAlgebra.Dispatch
variable (v : Node) (c : GeneratorCoset v.H)
    (w : List (v.ambient c)) (Q : Subgroup (v.ambient c))
    (r : Option (GeneratorCoset Q))

def localSet : Set (v.ambient c) := {g | g.val * c.rep ∈ v.solutions}

theorem steady (hw : listGroup w ≤ v.keep (v.ambient c)) (z : v.ambient c)
    (hz : z ∈ listGroup w) (g : v.ambient c) :
    z*g ∈ v.localSet c ↔ g ∈ v.localSet c := by
  have hx : v.v.q.task.action.subspaces.act (rowSpan v.F (v.orbit v.left)) z.val =
      rowSpan v.F (v.orbit v.left) := hw hz
  unfold orbit at hx
  simp only [localSet,solutions,Subgroup.coe_mul,mixedSet_eq _
    v.B.coeff v.v.q.task.commutes,Set.mem_ofPred_eq,RightAction.act_mul,hx]

def returnAnswer := Result.shift (v.ambient c).subtype c.rep (Batch.adjoin Q w r)

theorem restored [hn : (listGroup w).Normal] (hw : listGroup w ≤ v.keep (v.ambient c))
    (e : listGroup w ⊔ Q = ⊤) (necessary : v.solutions ⊆ c.solutions)
    (hr : answers r = Q.subtype ⁻¹' v.localSet c) :
    answers (v.returnAnswer c w Q r) = v.solutions := by
  have localEq : answers (Batch.adjoin Q w r) = v.localSet c := by
    rw [Batch.adjoin_exact (listGroup w) Q w rfl,hr]
    ext g
    constructor
    · rintro ⟨z,hz,j,hj,rfl⟩
      exact (v.steady c w hw z hz j.val).mpr hj
    intro hg
    have h : g ∈ listGroup w ⊔ Q := e ▸ Subgroup.mem_top _
    obtain ⟨z,hz,j,hj,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp h
    exact ⟨z,hz,⟨j,hj⟩,(v.steady c w hw z hz j).mp hg,rfl⟩
  rw [returnAnswer,Result.shift_exact,localEq]
  ext g
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact hj
  intro hg
  refine ⟨⟨g*c.rep⁻¹,necessary hg⟩,?_,inv_mul_cancel_right _ _⟩
  change g*c.rep⁻¹*c.rep ∈ v.solutions
  rwa [inv_mul_cancel_right]

end Node

end GI.LogSquared.FrameRAM
end
