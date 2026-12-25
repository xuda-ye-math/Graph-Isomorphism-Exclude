module

public import Isomorphism.LogSquared.FrameRAM.ColumnRestricted

@[expose] public section

/-! # Column comparison preserves the complete mixed transporter -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
namespace Column
variable (v : Node) (i : Fin v.B.m)

theorem moved (g : v.H) (x : v.V) :
    (family v).move (cut v i x) g = cut v i (v.operator g x) := by
  have k : (v.operator g).toLinearMap.comp (project v i) =
      (project v i).comp (v.operator g).toLinearMap :=
    LinearMap.ext (commutes v i g)
  have a := v.v.q.task.action.cyclic_map v.B.coeff v.v.q.task.commutes x g
  change (rowSpan v.F (cyclicRows v.B.coeff x)).map (v.operator g).toLinearMap =
      rowSpan v.F (cyclicRows v.B.coeff (v.operator g x)) at a
  change ((rowSpan v.F (cyclicRows v.B.coeff x)).map
    (project v i)).map (v.operator g).toLinearMap = _
  rw [← Submodule.map_comp,k,Submodule.map_comp,a]
  rfl

theorem exact (h : v.Thin) :
    {g | (action v i).subspaces.act (space v i v.left) g = space v i v.right} =
      v.solutions := by
  apply Set.ext
  intro g
  change ((family v).inside (stable v i)).move (space v i v.left) g = space v i v.right ↔
    ∃ u : v.Cˣ, MulOpposite.op u.val • v.operator g v.left = v.right
  rw [space,space,(family v).inside_iff (stable v i) (contained v i _) (contained v i _),
    moved,← cyclicRows_iff v.B.coeff]
  exact ⟨h.reflects i _ _,fun e => congrArg (Submodule.map (project v i)) e⟩
end Column

end Node

end GI.LogSquared.FrameRAM
end
