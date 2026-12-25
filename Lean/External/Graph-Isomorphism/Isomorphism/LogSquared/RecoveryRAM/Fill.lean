module

public import Isomorphism.LogSquared.RecoveryRAM.Board

@[expose] public section

/-! # The substituted grid retains every vector reply and every call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced

namespace Board
variable (b : Board)

variable (q : b.N.VectorPair)

abbrev fill := VectorRoute.fill b.C b.B q
abbrev grid := b.port.output (b.fill q)
abbrev cell (a c : b.C.Row) := b.B.compare (b.C.row q.source a) (b.C.row q.target c)
abbrev entry (a c : b.C.Row) := Solvable.reply b.act (b.C.entries (b.grid q) a c)

theorem requests :
    (b.fill q).requests b.port.f = b.C.pairs.flatMap
      (fun p => (b.cell q p.1 p.2).requests b.port.f) := by
  unfold fill VectorRoute.fill
  simp only [Query.requests_substitute,GI.Vector.Affine.Frame.Restriction.batch,
    GI.Tables.Collect.requests,List.flatMap_assoc,cell,Equations.Linear.compare]
  rfl

theorem log :
    b.C.pairs.flatMap (fun p => b.port.log (b.cell q p.1 p.2)) = b.port.log (b.fill q) := by
  unfold Sweep.Port.log events
  rw [b.requests,List.flatMap_assoc]

theorem value (a c : b.C.Row) :
    b.grid q (a,c) = b.port.output (b.cell q a c) := by
  unfold grid Sweep.Port.output fill cell VectorRoute.fill Equations.Linear.compare
  rw [Query.run_substitute,Query.run_substitute]
  exact GI.Tables.Collect.at_index _ _ _ _ (b.C.covers a c)

theorem passes (hv : b.child.Valid) :
    b.C.passes (b.grid q) b.hg = true :=
  b.C.pass_of_good q.source q.target _ b.hg
    (VectorRoute.fill_exact b.C b.B q b.port.f (fun t _ => hv t))

abbrev table (hv : b.child.Valid) := b.C.checked (b.grid q) b.hg (b.passes q hv)

end Board

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
