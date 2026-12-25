module

public import Isomorphism.LogSquared.FrameRAM.HomogeneousField

@[expose] public section

/-! # A linear image plus a scaled translation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.Auxiliary.SingleExponential.Linearization
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections Double.Base
namespace Homogeneous

variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}

theorem add (h : Shown Γ b) {x y : ∀ i, V i} {r : ∀ i, ZMod (p i)}
    (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i)))
    (hr : Word Γ (fun i => vector (prime (p i)) (r i))) :
    Word Γ (fun i => vector (b i) (x i + r i • y i)) := by
  have z := Elimination.scale_row h.prime (coefficient hr) hy
  exact (Elimination.sub_row h.prime hx (Elimination.neg_row h.prime z)).congr
    fun _ => by rw [sub_neg_eq_add]

end Homogeneous

end GI.LogSquared.FrameRAM
end
