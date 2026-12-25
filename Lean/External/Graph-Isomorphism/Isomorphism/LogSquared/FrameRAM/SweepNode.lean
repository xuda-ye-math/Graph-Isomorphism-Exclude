module

public import Isomorphism.LogSquared.FrameRAM.SweepClose

@[expose] public section

/-! # Represent the current coset by the same panel with a translated target -/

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

variable (v : Node) (c : GeneratorCoset v.H)

def seeded : Seeds (v.ambient c) := by
  let _ := Finite.of_injective _ v.faithful
  have e : listGroup (compressGenerators c.generators) = v.ambient c :=
    listGroup_compressGenerators _
  refine ⟨asMembers _ _ e,asMembers_generated _ _ _,?_⟩
  rw [asMembers,List.length_map,List.length_attach,← e]
  exact compressWith_order groupMember_spec _

def currentInput : Instance v.p v.Y v.z where
  P := v.v.P
  d := v.v.d
  Output := Option (GeneratorCoset (v.ambient c))
  q := {
    H := v.ambient c
    incl := v.v.q.incl.comp ((v.ambient c).subtype)
    injective := v.v.q.injective.comp (v.ambient c).subtype_injective
    seeds := v.seeded c
    F := v.F
    V := v.V
    C := v.C
    task := onKernel v.v.q.task (v.ambient c)
    x := v.left
    y := v.operator c.rep⁻¹ v.right
    size := v.v.q.size
    restore := fun r => r.answer }

def current : Node where
  p := v.p
  Y := v.Y
  z := v.z
  v := v.currentInput c
  B := ⟨v.B.e,v.B.m,v.B.n,v.B.field,v.B.coeff,v.B.space⟩
  degree := v.degree
  act := v.act.comp ((v.ambient c).subtype)
  faithful := v.faithful.comp (v.ambient c).subtype_injective


theorem current_iff (g : v.ambient c) : g ∈ (v.current c).solutions ↔ g.val*c.rep ∈ v.solutions := by
  let ρ := v.v.q.task.action
  let τ := ρ.comap (v.ambient c).subtype
  have hc := v.v.q.task.commutes
  change g ∈ mixedSet τ v.C v.left (ρ.act c.rep⁻¹ v.right) ↔
    g.val*c.rep ∈ mixedSet ρ v.C v.left v.right
  rw [mixedSet_eq τ v.B.coeff (fun g => hc g.val),mixedSet_eq ρ v.B.coeff hc]
  change ρ.subspaces.act (rowSpan v.F (cyclicRows v.B.coeff v.left)) g.val =
    rowSpan v.F (cyclicRows v.B.coeff (ρ.act c.rep⁻¹ v.right)) ↔
    ρ.subspaces.act (rowSpan v.F (cyclicRows v.B.coeff v.left)) (g.val*c.rep) =
      rowSpan v.F (cyclicRows v.B.coeff v.right)
  rw [← ρ.cyclic_map v.B.coeff hc,RightAction.act_mul,RightAction.act_eq_iff _ _ _ c.rep,eq_comm]

end Node

end GI.LogSquared.FrameRAM
end
