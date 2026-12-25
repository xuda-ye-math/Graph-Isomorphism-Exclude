module

public import Isomorphism.LogSquared.RelativeRAM.Table.Columns

@[expose] public section

/-! # Choosing the exact transporter on the parent orbit -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (columns alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.ShortRead

structure Spot where
  x : Atlas
  z : x.Task
  board : x.Board z
  large : 2 ≤ board.n
  a : Fin (board.arity large)
  b : Fin (board.arity large)

namespace Spot

variable (z : Spot)
abbrev D := z.x.E
abbrev R := z.D.base
abbrev p := z.board.parent z.large
abbrev σ := z.board.upper z.large
abbrev c := z.board.cell
abbrev q := (z.p.children z.a).points.length
abbrev search := transporter z.R z.σ z.a z.b
abbrev pair := bundle z.R z.p z.a z.b z.c

theorem present : z.search.isSome := by
  obtain ⟨g,hg⟩ := z.board.orbit z.large z.a z.b
  have he : g ∈ (GeneratorCoset.interpret z.search).solutions := by
    rw [search,transporter_exact]
    exact hg
  cases e : z.search with
  | none =>
    rw [e] at he
    exact False.elim he
  | some _ => rfl

abbrev transport := z.search.get z.present
abbrev u := z.transport.rep
abbrev grid := z.p.grid z.a z.c z.u
abbrev raw := First.Blocks.raw z.R z.p z.a z.c z.u

theorem found : transporter z.R z.σ z.a z.b = some z.transport :=
  (Option.some_get z.present).symm

theorem matchRows : z.σ.act z.a z.u = z.b :=
  Layer.moves _ _ _ z.found

theorem paired : z.pair.output = true :: z.raw.encode := by
  rw [pair,output_wire,alignOutput,z.found]
  rfl


abbrev T : Aligned z.x.A := ⟨_,_,z.board.action,z.σ,z.p,z.a,z.u,z.c⟩
abbrev K := z.T.nested z.D
abbrev contains := VisibleTable.inside z.D z.T z.x.entry z.board.invariant
abbrev invariant := VisibleTable.fixed z.D z.T z.board.invariant
abbrev localGroup : Fiber := ⟨z.x,z.T.acting,z.K,z.contains⟩
abbrev child := z.T.restricted z.D
abbrev hp := z.board.primitive z.large z.a
abbrev hn : z.q ≤ z.x.X.N := (z.p.count_le z.a).trans (z.board.bounded.trans z.z.bound)

variable (main : GI.CFSG) (r : Rates)
abbrev task := z.board.pair main r z.large z.a z.b
abbrev primitive :=
  VisibleTable.primitive z.K z.x.h z.x.fee z.T.action z.hp z.contains z.invariant
    main z.z.he r z.z.hd z.x.hk z.hn z.child

theorem aligned :
    z.task main r = .charge z.x.fee (.charge z.x.fee
      ((z.primitive main r).bind (fun y => .done (z.T.restore z.D y)))) := by
  unfold task Atlas.Board.pair VisibleTable.pair VisibleTable.align
  erw [z.found]
  rfl

end Spot

end GI.LogSquared.Wide.Wire.RelativeRun
end
