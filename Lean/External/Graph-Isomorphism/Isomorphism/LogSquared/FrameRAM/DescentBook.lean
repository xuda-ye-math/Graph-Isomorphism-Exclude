module

public import Isomorphism.LogSquared.FrameRAM.DescentLetters
public import Isomorphism.LogSquared.FrameRAM.SubtableList
public import Isomorphism.LogSquared.FrameRAM.DescentFind

@[expose] public section

/-! # Restricted tables for the descendant and the indexing of their sites -/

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
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {x : b.Mark}

namespace Descent
variable (c : Descent x) {p : b.node.Model}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead GI.LogSquared.Models
variable (p : b.node.Model)

variable {l : List b.node.v.P.I} (D : b.node.Book l)

def orderTable (hn : l.Nodup) : CoverTable (c.child p).v.P.I where
  rows := positions (b := b) l
  all := Survive.full _ _ (fun j => List.mem_iff_get.mpr ⟨D.pos j,D.index j⟩)
  unique := Survive.distinct _ _ hn

def book (hn : l.Nodup) : (c.child p).Book (positions (b := b) l) where
  vec := Subtable.table (c.vector p) D.vec (c.vector_injective p)
  dual := Subtable.table (c.form p) D.dual (c.form_injective p)
  pos := Roster.position (c.orderTable p D hn)
  index := Roster.retrieve (c.orderTable p D hn)

end Descent

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
