module

public import Isomorphism.LogSquared.FrameRAM.LocalCrossNames
public import Isomorphism.LogSquared.FrameRAM.LocalAtomCoordinate

@[expose] public section

/-! # Axis maps and passive projection evaluated on gate elements -/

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
variable {z : α → Cross}
namespace Visible
variable (h : Visible Γ z)
include h
variable {j : ∀ i, (z i).I} (hj : Num Γ (fun i => Roster.rank (z i).sites (j i)))
include hj

theorem fixed (x : ∀ i, (z i).group)
    (hx : Scan.Table Γ (fun i => (z i).v.act (x i).val)) :
    Label Γ (a := fun i => ((z i).localAt (j i)).quiet)
      (fun i => ((z i).pool (x i)).2 (j i)) :=
  ((h.parts hj).high.quiet (h.parts hj).initial
    (fun i => ((z i).localAt (j i)).direct)).toRead.inRange
    (a := fun i => ((z i).localAt (j i)).space.fixedAction ((z i).localAt (j i)).E)
    (g := fun i => (z i).projection (j i) (x i).val)
    (h.projected hj (fun i => (x i).val) hx)

omit hj in
theorem axis {k : ∀ i, (z i).names} (hk : Num Γ (fun i => Roster.rank (z i).axes (k i)))
    (x : ∀ i, (z i).group) (hx : Scan.Table Γ (fun i => (z i).v.act (x i).val)) :
    MatchPlay.Mark Γ (fun i => (z i).deck (k i))
      (fun i => (z i).axis (k i) (x i)) := by
  obtain ⟨a,b⟩ := h.lengths.split k hk
  exact (h.parts a).coordinate b
    (fun i => ⟨(z i).projection (k i).1 (x i).val,
      (gate_iff _ _ _).mp (x i).property (k i).1⟩)
    (h.projected a (fun i => (x i).val) hx)

end Visible
end Cross
end Local

end Node

end GI.LogSquared.FrameRAM
end
