module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsEdges
public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyPrimaryRowsRead

@[expose] public section

/-! # Represent the difference of two projection lifts on the operator quotient -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
open GI.RAM.Auxiliary.SingleExponential GI.Service
namespace Primary
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections GI.RAM.Auxiliary.SingleExponential.BasisRAM
namespace Rows
variable {w : Route} {s : Source w} {d : Equation s} (r : Rows d)
abbrev meet (u : d.Slice) (x : List d.V) :=
  Fiber.slice (BasisRAM.axes d.b) LinearMap.id u.rows x
theorem meet_span (u : d.Slice) (x : List d.V) :
    rowSpan (ZMod w.p) (meet u x) = rowSpan (ZMod w.p) x ⊓ u.U := by
  rw [meet,Fiber.slice_span,u.spans]
  rfl

variable (u : d.Slice)
abbrev start := Operators.choose d.b r.xs u.rows
abbrev finish := Operators.choose d.b r.ys u.rows
abbrev pieces := Operators.rows d.b (r.xs ++ u.rows) (meet u r.xs)

theorem pieces_eq : rowSpan (ZMod w.p) (r.pieces u) = window (r.X ⊔ u.U) (r.X ⊓ u.U) := by
  rw [pieces,Operators.rows_exact,meet_span,rowSpan_append,u.spans]

def point : Equation s where
  V := End (ZMod w.p) d.V
  n := d.n*d.n
  b := Operators.basis d.b
  E := {
    linear := d.ρ.onEnd
    delta := fun g => d.ρ.onEnd.act g (r.start u) - r.start u
    law := by
      intro g t
      simp only [d.ρ.onEnd.act_mul,map_sub,sub_add_sub_cancel]
    target := r.finish u - r.start u }

variable (h : r.Fixed u)
def ambiguity : (r.point u).Slice where
  U := window (r.X ⊔ u.U) (r.X ⊓ u.U)
  stable := r.stable u h
  rows := r.pieces u
  spans := r.pieces_eq u

theorem difference_eq : (r.ambiguity u h).up.fibre = r.hit := by
  ext g
  change (window (r.X ⊔ u.U) (r.X ⊓ u.U)).mkQ (d.ρ.onEnd.act g (r.start u) - r.start u) =
    (window (r.X ⊔ u.U) (r.X ⊓ u.U)).mkQ (r.finish u - r.start u) ↔ d.ρ.subspaces.act r.X g = r.Y
  rw [map_sub,map_sub,sub_left_inj]
  have p : Projects u.U r.X (r.start u) := u.spans ▸ Operators.choose_exact d.b r.xs u.rows
  have q : Projects u.U r.Y (r.finish u) := u.spans ▸ Operators.choose_exact d.b r.ys u.rows
  have a := d.ρ.move_projection u.stable p g
  have lo := (inf u r.X g).symm.trans (show d.ρ.subspaces.act (r.X ⊓ u.U) g = _ from (h g).1)
  have hi := (sup u r.X g).symm.trans (show d.ρ.subspaces.act (r.X ⊔ u.U) g = _ from (h g).2)
  rw [a.equal_iff q lo hi,lo,hi,← (r.same u h).1,← (r.same u h).2]
  exact Submodule.Quotient.eq _

end Rows
end Primary
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
