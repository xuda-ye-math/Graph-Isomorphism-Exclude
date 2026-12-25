module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankNode
public import Isomorphism.LogSquared.FrameRAM.Sites

@[expose] public section

/-! # Read individual active labels in the faithful cover numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Positions.Mixed.Passive.DualAxis GI.LogSquared.FrameRAM
attribute [local instance] rowBase rowTower

theorem quietAt (t : Query) (g : HeavyProduct t.a.D) (j : Heavy t.a.A t.a.w t.a.u) :
    t.a.idleAt (assignment t.a.D g) j.val ↔ t.node.quiet g j := by
  rw [idleAt,and_iff_right (assignment_fixed t.a.D g j)]
  change GI.LogSquared.Positions.Mixed.Chart.baseAt t.a.D
    (fun k => t.a.D.encode _ (g k)) j.val = 1 ↔ g j = 1
  rw [GI.LogSquared.Positions.Mixed.Chart.baseAt,dite_eq_left j.property]
  let f := (t.a.D.lifted.locals (t.a.A.color j.val)).subtype.comp (t.a.D.encode _).toMonoidHom
  change f (g j) = 1 ↔ _
  rw [← map_one f]
  exact ((t.a.D.lifted.locals _).subtype_injective.comp (t.a.D.encode _).injective).eq_iff

theorem sites (h : Displayed Γ q) :
    Node.Sites Γ (fun i => (q i).node) (fun i => heavyOrder (q i).a.D) := by
  refine ⟨fun _ => suborder_full _ _, h.board.names.heavyList.count, ?_⟩
  intro β Δ e inc g j hg hj
  let b := fun i => (q (e i)).a
  let k := fun i => (heavyOrder (b i).D).get (j i)
  have names := h.board.names.pull inc
  have hk : Num Δ (fun i => ((b i).numberAt (k i).val).val) :=
    names.heavyList.get j hj
  have z := names.toLengths.idle (fun i => assignment (b i).D (g i)) hg
    (fun i => (k i).val) hk
  exact z.congr fun i => congrArg bit (propext (quietAt (q (e i)) (g i) (k i)))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
