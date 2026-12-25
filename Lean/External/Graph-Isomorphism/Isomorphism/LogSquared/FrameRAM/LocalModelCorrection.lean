module

public import Isomorphism.LogSquared.FrameRAM.LocalModelLift

@[expose] public section

/-! # Computing normalized differences at every coupled label -/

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
abbrev adjust (u : Coupled) (x : u.D.position) : u.D.position :=
  x * (u.fibres.rep (u.D.simple x))⁻¹

theorem difference {a : α → Space} (d : Read Γ a) (x y : ∀ i, (a i).G)
    (hx : Label Γ x) (hy : Label Γ y) : Label Γ (a := a) (fun i => x i * (y i)⁻¹) :=
  d.mul hx (d.inv hy)

theorem Visible.adjust {u : α → Coupled} (h : Visible Γ u)
    (x : ∀ i, (u i).D.position) (hx : Num Γ (fun i => Roster.rank (u i).labels (x i))) :
    Num Γ (fun i => Roster.rank (u i).labels ((u i).adjust (x i))) := by
  have t := h.inherited.toRead
  have s := h.preimage (fun i => (u i).D.simple (x i)) (h.simple x hx)
  exact difference (a := fun i => (u i).inherited) t x
    (fun i => (u i).fibres.rep ((u i).D.simple (x i))) hx s
end Coupled
end Local

end Node

end GI.LogSquared.FrameRAM
end
