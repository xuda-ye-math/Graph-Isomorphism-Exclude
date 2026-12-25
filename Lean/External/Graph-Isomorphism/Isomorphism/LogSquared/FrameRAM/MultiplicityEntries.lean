module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityArrays

@[expose] public section

/-! # Read each rectangular entry through a single scaled projection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

open Blocks.Motion
attribute [local instance] tower
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {I : α → Type} [∀ i, DecidableEq (I i)]
    {K : ∀ i, I i → Type} [∀ i j, Field (K i j)] [∀ i j, Algebra (ZMod (p i)) (K i j)]
    {d : ∀ i, I i → ℕ} [∀ i j, NeZero (d i j)]
    {Z : α → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module (ZMod (p i)) (Z i)]
    [∀ i, Module (ProductRing (K i) (d i)) (Z i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (Z i)}
    {j : ∀ i, I i} {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i (j i))}

namespace Cells
variable (h : Cells Γ K d b j c)
include h

theorem copies : Num Γ (fun i => Blocks.Motion.count (K i) (d i) (Z i) (j i)) :=
  h.visible.copies

theorem entry (z : ∀ i, Z i) (hz : Word Γ (fun i => vector (b i) (z i)))
    (r : ∀ i, Fin (Blocks.Motion.count (K i) (d i) (Z i) (j i)))
    (t : ∀ i, Fin (d i (j i))) (hr : Num Γ (fun i => (r i).val))
    (ht : Num Γ (fun i => (t i).val)) :
    Word Γ (fun i => vector (c i) (arrays (K i) (d i) (Z i) (b i) (z i) (j i) (r i) (t i))) := by
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  have e := h.apply inc (fun _ => 0) t (fun _ => 1) z (Num.const Γ 0) ht h.field.one hz
  exact h.visible.entry (fun i => pick (K i) (d i) (Z i) (j i) (t i) (z i)) e r hr

end Cells
end Multiplicity

end GI.LogSquared.FrameRAM
end
