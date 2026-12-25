module

public import Isomorphism.LogSquared.FrameRAM.LocalModelPairs

@[expose] public section

/-! # The multiplication table of the paired cover -/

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
variable (u : Coupled)

theorem eq_iff (x y : u.D.position) :
    u.D.first x = u.D.first y ∧ u.D.second x = u.D.second y ↔ x = y :=
  ⟨fun h => Subtype.ext (Prod.ext h.1 h.2),by rintro rfl; exact ⟨rfl,rfl⟩⟩

theorem mul_iff (x y z : u.D.position) :
    u.D.first x * u.D.first y = u.D.first z ∧
    u.D.second x * u.D.second y = u.D.second z ↔ x * y = z := u.eq_iff (x * y) z

abbrev size := u.labels.rows.length

namespace Visible
variable {u : α → Coupled} (h : Visible Γ u)
include h


theorem total : Num Γ (fun i => (u i).size) := h.labels.count

theorem law (x y z : ∀ i, (u i).D.position)
    (hx : Num Γ (fun i => Roster.rank (u i).labels (x i)))
    (hy : Num Γ (fun i => Roster.rank (u i).labels (y i)))
    (hz : Num Γ (fun i => Roster.rank (u i).labels (z i))) :
    Num Γ (fun i => bit (x i * y i = z i)) := by
  have a := h.parts x hx
  have b := h.parts y hy
  have c := h.parts z hz
  have l := h.base.product (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ _ _ _ a.1 b.1 c.1
  have r := h.choice.rightTest _ _ _ a.2 b.2 c.2
  exact (bit_and l r).congr fun i => congrArg bit (propext ((u i).mul_iff _ _ _))

end Visible
end Coupled
end Local

end Node

end GI.LogSquared.FrameRAM
end
