module

public import Isomorphism.LogSquared.FrameRAM.AdjustBand

@[expose] public section

/-! # Compute one corrected multiplicity vector in prime coordinates -/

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


theorem move (t : ∀ i, Fin (d i (j i))) (ht : Num Γ (fun i => (t i).val))
    (L : ∀ i, Z i → Z i)
    (act : ∀ z : ∀ i, Z i, Word Γ (fun i => vector (b i) (z i)) →
      Word Γ (fun i => vector (b i) (L i (z i))))
    (x : ∀ i, corner (K i) (d i) (Z i) (j i))
    (hx : Word Γ (fun i => vector (ExtensionRows.tower (c i)
      (native (K i) (d i) (Z i) (j i) (b i))) (x i))) :
    Word Γ (fun i => vector (ExtensionRows.tower (c i)
      (native (K i) (d i) (Z i) (j i) (b i)))
        (pick (K i) (d i) (Z i) (j i) (t i)
          (L i (place (K i) (d i) (Z i) (j i) 0 (x i))))) :=
  h.extract t ht _ (act _ (h.insert (fun _ => 0) (Num.const Γ 0) x hx))

end Cells
end Multiplicity

end GI.LogSquared.FrameRAM
end
