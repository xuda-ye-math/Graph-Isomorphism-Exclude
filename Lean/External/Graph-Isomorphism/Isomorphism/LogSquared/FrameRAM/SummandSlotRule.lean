module

public import Isomorphism.LogSquared.FrameRAM.SummandSlotLookup

@[expose] public section

/-! # Use one multiplication test for identity and translation searches -/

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
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead
namespace Slot
namespace FiniteTable

structure Rule (Γ : Formula.Context α) {G : α → Type} [∀ i, Group (G i)]
    (a : ∀ i, CoverTable (G i)) : Prop where
  length : Num Γ (span a)
  law : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y z : ∀ i, G (e i),
    Num Δ (fun i => Roster.rank (a (e i)) (x i)) →
    Num Δ (fun i => Roster.rank (a (e i)) (y i)) →
    Num Δ (fun i => Roster.rank (a (e i)) (z i)) →
    Num Δ (fun i => bit (x i * y i = z i))

variable {G : α → Type} [∀ i, Group (G i)] {a : ∀ i, CoverTable (G i)}
    (r : Rule Γ a)
include r

theorem Rule.identity : Num Γ (fun i => Roster.rank (a i) 1) := by
  have k := entries (Γ := Γ) a
  have inc : Inclusion Γ (Γ.bindFin (span a)) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact one a r.length (r.law inc (item a) (item a) (item a) k k k)

theorem Rule.translate (x y : ∀ i, G i)
    (hx : Num Γ (fun i => Roster.rank (a i) (x i)))
    (hy : Num Γ (fun i => Roster.rank (a i) (y i))) :
    Num Γ (fun i => Roster.rank (a i) (x i * (y i)⁻¹)) := by
  have inc : Inclusion Γ (Γ.bindFin (span a)) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  exact move a r.length x y (r.law inc (item a) (fun z => y z.1) (fun z => x z.1)
    (entries a) (hy.liftFin _) (hx.liftFin _))

end FiniteTable
end Slot

end Summand

end Node

end GI.LogSquared.FrameRAM
end
