module

public import Isomorphism.LogSquared.FrameRAM.LocalModelCoupled

@[expose] public section

/-! # Computing the fiber product of the two actual cover tables -/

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
open GI.LogSquared.Wide.Wire GI.Service DualAxis
open GI.Vector.Homogeneous.Split.Atoms GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup Summand.Slot
namespace Coupled
namespace Visible
variable {u : α → Coupled} (h : Visible Γ u)
include h
set_option maxHeartbeats 660000 in
theorem pairs (x : ∀ i, (u i).D.H × (u i).model.cover.G)
    (hx : Num Γ (fun i => Roster.rank (u i).box (x i))) :
    Num Γ (fun i => bit (x i ∈ Set.range (u i).D.position.subtype)) := by
  have both := Grid.split (fun i => (u i).left) (fun i => (u i).right) h.choice.count x hx
  apply ((h.source (fun i => (x i).1) both.1).eq (h.choice.target (fun i => (x i).2) both.2) h.choice.ready).congr
  exact fun i => congrArg bit (propext ((u i).inside (x i)))

theorem labels : Subtable.Read Γ (fun i => (u i).D.position.subtype)
    (fun i => (u i).box) (fun i => (u i).D.position.subtype_injective) := by
  have n : Num Γ (fun i => (u i).box.rows.length) :=
    (h.base.order.mul h.choice.count).congr fun _ => (Grid.count _ _).symm
  apply Subtable.read _ _ n
  apply (h.extend _).pairs
  exact (Num.finIndex Γ _).congr fun z => (Roster.rank_at (u z.1).box z.2).symm

theorem parts (x : ∀ i, (u i).D.position)
    (hx : Num Γ (fun i => Roster.rank (u i).labels (x i))) :
    Num Γ (fun i => Roster.rank (u i).left ((u i).D.first (x i))) ∧
    Num Γ (fun i => Roster.rank (u i).right ((u i).D.second (x i))) :=
  Grid.split (fun i => (u i).left) (fun i => (u i).right) h.choice.count
    (fun i => (x i).val) (h.labels.rank x hx)
end Visible
end Coupled
end Local

end Node

end GI.LogSquared.FrameRAM
end
