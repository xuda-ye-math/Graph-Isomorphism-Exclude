module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankClip
public import Isomorphism.LogSquared.FrameRAM.ImageRoom

@[expose] public section

/-! # Use the root equalizer on the whole ambient product after arbitrary coordinate deletion -/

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

open PrefixRead BranchPlan.Reached GI.LogSquared.Positions

abbrev forgetUnit (t : Query) : t.node.Universe →* t.node.H :=
  MonoidHom.fst _ _

theorem forgetUnit_inj (t : Query) : Function.Injective t.forgetUnit :=
  fun _ _ h => Prod.ext h (Equiv.ext fun _ => @Subsingleton.elim Unit _ _ _)

def room (t : Query) : Node.Model.Room t.world where
  host := ⊤
  contains _ := Subgroup.mem_top _
  closed _ _ _ := Subgroup.mem_top _
  solve u hu _ := t.meet (t.forgetUnit.comp u) (t.forgetUnit_inj.comp hu)

theorem roomReady (h : Displayed Γ q) :
    Node.Model.Ready Γ (a := fun i => (q i).node) (p := fun i => (q i).world)
      (fun i => (q i).room) := by
  intro β Δ e inc J _ u hu _
  exact meetRead h inc (J := J) (fun i => (q (e i)).forgetUnit.comp (u i))
    (fun i => (q (e i)).forgetUnit_inj.comp (hu i))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
