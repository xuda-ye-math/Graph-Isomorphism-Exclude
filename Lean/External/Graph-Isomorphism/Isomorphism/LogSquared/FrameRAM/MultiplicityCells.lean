module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityCorner

@[expose] public section

/-! # Derive prime access to every multiplicity vector from elementary matrix actions -/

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

structure Cells (Γ : Formula.Context α) (K : ∀ i, I i → Type) [∀ i j, Field (K i j)]
    [∀ i j, Algebra (ZMod (p i)) (K i j)] (d : ∀ i, I i → ℕ)
    [∀ i, Module (ProductRing (K i) (d i)) (Z i)]
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (Z i)) (j : ∀ i, I i)
    (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i (j i))) : Prop where
  ambient : Shown Γ b
  field : Nonunit.Visible Γ c
  width : Num Γ (fun i => d i (j i))
  apply : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (r s : ∀ i, Fin (d (e i) (j (e i)))) (a : ∀ i, K (e i) (j (e i))) (v : ∀ i, Z (e i)),
    Num Δ (fun i => (r i).val) → Num Δ (fun i => (s i).val) →
    Word Δ (fun i => vector (c (e i)) (a i)) → Word Δ (fun i => vector (b (e i)) (v i)) →
    Word Δ (fun i => vector (b (e i)) (cell (K (e i)) (d (e i)) (j (e i))
      (r i) (s i) (a i) • v i))

namespace Cells
variable (h : Cells Γ K d b j c)
include h

theorem visible :
    Visible Γ b c (fun i => split (p := p i) (K i) (d i) (Z i) (j i)) := by
  refine ⟨h.ambient,h.field,?_⟩
  intro β Δ e inc a v ha hv
  apply (h.apply inc (fun _ => 0) (fun _ => 0) a v (Num.const Δ 0) (Num.const Δ 0) ha hv).congr
  intro i
  rw [scaled]

end Cells
end Multiplicity

end GI.LogSquared.FrameRAM
end
