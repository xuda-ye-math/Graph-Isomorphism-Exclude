module

public import Isomorphism.LogSquared.FrameRAM.Moves

@[expose] public section

/-! # The linear selector consumes only the matrix list and the prime coordinates -/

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
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
variable {p : ℕ} [Fact p.Prime] (a : Moves p)

abbrev entry (x : a.V ≃ₗ[ZMod p] a.V) := ((BasisRAM.axes a.b).gens.map x).map
  (Affine.values (BasisRAM.axes a.b))
abbrev write := Codec.nat.list.list.list.put (a.steps.map a.entry)

theorem matrices_eq : Affine.matrices a.frame = a.write := by
  change Codec.nat.list.list.list.put
      (a.seeds.map fun g => a.entry g.val.symm) = _
  have q := congrArg (List.map (fun x => a.entry x.symm)) a.expose
  rw [List.map_map,labels,List.map_map] at q
  have z : (fun x => a.entry x.symm) ∘ LinearEquiv.symm = a.entry := by
    funext t
    rfl
  rw [z] at q
  exact congrArg Codec.nat.list.list.list.put q

theorem count : a.frame.gens.length = a.steps.length :=
  (liftList_length _ _ le_rfl).trans (List.length_map _)

variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
structure Read (Γ : Formula.Context α) (a : ∀ i, Moves (p i)) : Prop where
  base : BasisRAM.Shown Γ (fun i => (a i).b)
  size : Num Γ (fun i => (a i).steps.length)
  written : Word Γ (fun i => (a i).write)
end Moves

end Node

end GI.LogSquared.FrameRAM
end
