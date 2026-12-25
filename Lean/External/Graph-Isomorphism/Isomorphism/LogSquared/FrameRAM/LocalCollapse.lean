module

public import Isomorphism.LogSquared.FrameRAM.LocalGroupMember

@[expose] public section

/-! # Canonical representatives of the fibers of a displayed map -/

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
structure Collapse (X Y : Type) where
  before : CoverTable X
  send : X → Y
  onto : Function.Surjective send

namespace Collapse
variable {X Y : Type} (c : Collapse X Y)

theorem attained (y : Y) : ∃ n, ∃ x, c.send x = y ∧ Roster.rank c.before x = n :=
  let e := c.onto y
  ⟨_,e.choose,e.choose_spec,rfl⟩

def rep (y : Y) : X := (Nat.find_spec (c.attained y)).choose

theorem right (y : Y) : c.send (c.rep y) = y := (Nat.find_spec (c.attained y)).choose_spec.1

theorem first (x : X) :
    Roster.rank c.before (c.rep (c.send x)) ≤ Roster.rank c.before x :=
  (Nat.find_spec (c.attained (c.send x))).choose_spec.2.le.trans
    (Nat.find_min' _ ⟨x,rfl,rfl⟩)

theorem inj : Function.Injective c.rep := Function.RightInverse.injective (c.right)

def after := Subtable.table c.rep c.before c.inj

theorem selected (x : X) : x ∈ Set.range c.rep ↔
    Roster.rank c.before (c.rep (c.send x)) = Roster.rank c.before x := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [right]
  · exact fun e => ⟨_,Roster.rank_inj c.before e⟩

theorem room : c.after.rows.length ≤ c.before.rows.length :=
  List.length_filterMap_le _ _

end Collapse
end Local

end Node

end GI.LogSquared.FrameRAM
end
