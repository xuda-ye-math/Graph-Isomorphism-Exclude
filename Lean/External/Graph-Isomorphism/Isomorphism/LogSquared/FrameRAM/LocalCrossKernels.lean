module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossBasis
public import Isomorphism.LogSquared.FrameRAM.LocalCrossValue
public import Isomorphism.LogSquared.MatchRAM.Kernels

@[expose] public section

/-! # Computing the equality relation of the coordinate kernels -/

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
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service GI.LogSquared.Wide.Wire
open FrameTree FrameTree.Levels
namespace Cross
variable {z : α → Cross} {d : ∀ i, (z i).Split}
namespace Listed
variable (h : Listed Γ d)
include h

theorem images {k : ∀ i, (z i).names} (hk : Num Γ (fun i => Roster.rank (z i).axes (k i))) :
    MatchPlay.Items Γ (fun i => (z i).deck (k i))
      (fun i => ((z i).generators (d i)).map ((z i).axis (k i))) := by
  let l := fun i => (z i).generators (d i)
  let n := fun i => (l i).length
  let f := fun i => ⇑((z i).deck (k i)).act ∘ ⇑((z i).axis (k i))
  have w := Atom.Probe.entries (l := l) (f := fun i => (z i).action)
    h.basis h.entry.degree
  have n₀ := Atom.Probe.count (l := l) (f := fun i => (z i).action) h.basis
  have w' := (h.toVisible.lift n).axis (k := fun y => k y.1) (hk.liftFin n)
    (fun y => (l y.1).get y.2) w
  exact Word.congr (Atom.Probe.mapTables (l := l) f n₀ w')
    (fun i => congrArg (Codec.permutation _).list.put List.map_map.symm)

theorem classes : Collapse.Visible Γ (fun i => (z i).classes) := by
  refine ⟨h.lengths.total,?_⟩
  intro β Δ e inc x y hx hy
  have a := h.pull inc
  apply (MatchPlay.sameKernel
    (a := fun i => (z (e i)).deck (x i)) (b := fun i => (z (e i)).deck (y i))
    (fun i => (z (e i)).axis (x i)) (fun i => (z (e i)).axis (y i))
    (fun i => (z (e i)).generators (d (e i))) (fun i => (z (e i)).top (d (e i)))
    (a.pair hx).choice (a.pair hy).choice (a.images hx) (a.images hy)).congr
  intro i
  exact congrArg bit (propext ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩)

end Listed
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
