module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutTransitSource
public import Isomorphism.LogSquared.FrameRAM.PacketSave
public import Isomorphism.LogSquared.FrameRAM.Ring

@[expose] public section

/-! # Transporting field, algebra, and operator tables to the child -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.FiniteAlgebra.Dispatch
namespace Transit
variable {α : Type} {Γ : Formula.Context α} {t : α → Transit}
variable (r : Junction.Read Γ (fun i => (t i).a)) (d : Data Γ (fun i => (t i).before))
include r d

theorem line : Channel.Read Γ (fun i => (t i).channel) := by
  refine ⟨r.total,r.terms,d.seeds,?_⟩
  exact Node.Summand.Assembly.transform (X := fun i => (t i).j.H)
    (n := fun i => (t i).a.degree) (m := fun i => (t i).q.degree)
    (fun i => (t i).j.seeds.entries) (fun i => (t i).old) (fun i => (t i).channel.both)
    r.total d.seeds (fun k x hx => (r.lift k).later (fun z => (t z.1).j.incl (x z)) hx)

theorem childData : Data Γ (fun i => (t i).child) := by
  have h := line r d
  refine ⟨d.field,d.n,d.m,h.n,h.generators,d.left,d.right,?_,?_⟩
  · intro β Δ e inc g x hg hx
    exact d.move inc (fun i => (t (e i)).channel.sectionAt (g i)) x
      ((h.pull inc).sectionAt g hg) hx
  intro β Δ e inc j x hj hx
  exact d.applyCoeff inc j x hj hx

theorem packet (faith : ∀ i, Function.Injective (t i).before.coeffMap) :
    Packet.Read Γ (fun i => (t i).child) :=
  Packet.read (Packet.save (childData r d) (d.algebra faith))

omit r in
theorem dimension : Num Γ (fun i => (t i).m) :=
  (d.field.size.mul d.n).congr fun i => (t i).before.dimension

end Transit
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
