module

public import Isomorphism.LogSquared.FrameRAM.SummandSlotSearch

@[expose] public section

/-! # Recover identity and inverse translations from a readable multiplication relation -/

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
variable {G : α → Type} [∀ i, Group (G i)] (a : ∀ i, CoverTable (G i))

abbrev span := fun i => (a i).rows.length
abbrev item := fun z : Σ i, Fin (span a i) => (a z.1).rows.get z.2
abbrev index := fun z : Σ i, Fin (span a i) => Roster.rank (a z.1) (item a z)

omit [∀ i, Group (G i)] in
theorem entries : Num (Γ.bindFin (span a)) (index a) :=
  (Num.finIndex Γ (span a)).congr fun z => (Roster.rank_at (a z.1) z.2).symm

variable (n : Num Γ (span a))
include n

theorem one
    (test : Num (Γ.bindFin (span a)) (fun z => bit (item a z * item a z = item a z))) :
    Num Γ (fun i => Roster.rank (a i) 1) :=
  uniqueRank a (fun _ => 1) (fun _ t => t * t = t) (fun _ _ => mul_eq_left) n test

theorem move (x y : ∀ i, G i)
    (test : Num (Γ.bindFin (span a)) (fun z => bit (item a z * y z.1 = x z.1))) :
    Num Γ (fun i => Roster.rank (a i) (x i * (y i)⁻¹)) :=
  uniqueRank a (fun i => x i * (y i)⁻¹) (fun i t => t * y i = x i)
    (fun _ _ => eq_mul_inv_iff_mul_eq.symm) n test

end FiniteTable
end Slot

end Summand

end Node

end GI.LogSquared.FrameRAM
end
