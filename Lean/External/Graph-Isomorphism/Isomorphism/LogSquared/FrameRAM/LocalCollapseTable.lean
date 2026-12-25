module

public import Isomorphism.LogSquared.FrameRAM.LocalCollapseVisible

@[expose] public section

/-! # Numbering distinct images and returning to their canonical preimages -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
namespace Collapse
variable {X Y : α → Type} {c : ∀ i, Collapse (X i) (Y i)}
namespace Visible
variable (d : Visible Γ c)
include d

theorem rows :
    Subtable.Read Γ (fun i => (c i).rep) (fun i => (c i).before)
      (fun i => (c i).inj) := by
  apply Subtable.read _ _ d.count
  let n := fun i => (c i).before.rows.length
  have hr := numbered (Γ := Γ) (fun i => (c i).before)
  apply (bit_eq_num ((d.lift n).locate (fun z => (c z.1).before.rows.get z.2) hr) hr).congr
  exact fun z => congrArg bit (propext ((c z.1).selected _).symm)

theorem length : Num Γ (fun i => (c i).after.rows.length) := d.rows.count

theorem ascend (y : ∀ i, Y i) (hy : Num Γ (fun i => Roster.rank (c i).after (y i))) :
    Num Γ (fun i => Roster.rank (c i).before ((c i).rep (y i))) :=
  d.rows.rank y hy

theorem descend (x : ∀ i, X i) (hx : Num Γ (fun i => Roster.rank (c i).before (x i))) :
    Num Γ (fun i => Roster.rank (c i).after ((c i).send (x i))) := by
  let n := fun i => (c i).after.rows.length
  apply row (L := fun i => (c i).after) d.length
  have hr := (d.lift n).ascend (fun z => (c z.1).after.rows.get z.2) (numbered _)
  apply (bit_eq_num ((d.locate x hx).liftFin n) hr).congr
  exact fun z => congrArg bit (propext ((Roster.rank_inj _).comp (c z.1).inj).eq_iff)

end Visible
end Collapse
end Local

end Node

end GI.LogSquared.FrameRAM
end
