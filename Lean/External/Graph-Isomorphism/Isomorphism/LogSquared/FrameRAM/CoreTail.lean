module

public import Isomorphism.LogSquared.FrameRAM.CoreOutput

@[expose] public section

/-! # Shift the target by the inverse label at the level of cyclic spans -/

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

variable (v : Node) (c : GeneratorCoset v.H) (Q : Subgroup (v.ambient c)) (s : Seeds Q)

def tailInput : Instance v.p v.Y v.z where
  P := v.v.P
  d := v.v.d
  Output := Option (GeneratorCoset Q)
  q := {
    H := Q
    incl := v.v.q.incl.comp (v.embed c Q)
    injective := v.v.q.injective.comp ((v.ambient c).subtype_injective.comp Q.subtype_injective)
    seeds := s
    F := v.F
    V := v.V
    C := v.C
    task := onKernel (onKernel v.v.q.task (v.ambient c)) Q
    x := v.left
    y := v.operator c.rep⁻¹ v.right
    size := v.v.q.size
    restore := fun r => r.answer }

def tailNode : Node where
  p := v.p
  Y := v.Y
  z := v.z
  v := v.tailInput c Q s
  B := ⟨v.B.e,v.B.m,v.B.n,v.B.field,v.B.coeff,v.B.space⟩
  degree := v.degree
  act := v.act.comp (v.embed c Q)
  faithful := v.faithful.comp ((v.ambient c).subtype_injective.comp Q.subtype_injective)

theorem tailSolutions :
    (v.tailNode c Q s).solutions = Q.subtype ⁻¹' v.localSet c := by
  let ρ := v.v.q.task.action
  let τ := ρ.comap (v.embed c Q)
  have hc := v.v.q.task.commutes
  change mixedSet τ v.C v.left (ρ.act c.rep⁻¹ v.right) =
    Q.subtype ⁻¹' {g : v.ambient c | g.val * c.rep ∈ mixedSet ρ v.C v.left v.right}
  rw [mixedSet_eq τ v.B.coeff (fun g => hc g.val.val),mixedSet_eq ρ v.B.coeff hc]
  ext g
  change ρ.subspaces.act (rowSpan v.F (cyclicRows v.B.coeff v.left)) g.val.val =
    rowSpan v.F (cyclicRows v.B.coeff (ρ.act c.rep⁻¹ v.right)) ↔
    ρ.subspaces.act (rowSpan v.F (cyclicRows v.B.coeff v.left)) (g.val.val*c.rep) =
      rowSpan v.F (cyclicRows v.B.coeff v.right)
  rw [← ρ.cyclic_map v.B.coeff hc,RightAction.act_mul,RightAction.act_eq_iff _ _ _ c.rep,eq_comm]

end Node

end GI.LogSquared.FrameRAM
end
