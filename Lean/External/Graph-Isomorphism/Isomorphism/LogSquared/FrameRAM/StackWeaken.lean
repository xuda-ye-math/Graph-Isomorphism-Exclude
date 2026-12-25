module

public import Isomorphism.LogSquared.FrameRAM.StackData

@[expose] public section

/-! # Reuse the factor operations when the row and column indices become available -/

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


omit [∀ i j, NeZero (d i j)] in
theorem Cells.pull (h : Cells Γ K d b j c)
    {β : Type} {Δ : Formula.Context β} {u : β → α} (inc : Inclusion Γ Δ u) :
    Cells Δ (Z := fun i => Z (u i)) (fun i => K (u i)) (fun i => d (u i))
      (fun i => b (u i)) (fun i => j (u i)) (fun i => c (u i)) := by
  refine ⟨h.ambient.weaken inc,h.field.weaken inc,h.width.weaken inc,?_⟩
  intro γ Ω v sub
  exact h.apply (e := u ∘ v) ⟨sub.port ∘ inc.port,fun k i =>
    (sub.value (inc.port k) i).trans (inc.value k (v i))⟩

end Multiplicity

end GI.LogSquared.FrameRAM
end
