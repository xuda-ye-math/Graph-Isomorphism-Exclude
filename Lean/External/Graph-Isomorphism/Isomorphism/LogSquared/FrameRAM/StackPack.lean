module

public import Isomorphism.LogSquared.FrameRAM.StackColumns

@[expose] public section

/-! # Read and assemble stacked maps in the tower basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.LogSquared.Wide.Wire.CoordinatePlay
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace Stacks
variable {p e n r : α → ℕ} [∀ i, Fact (p i).Prime] {K : α → Type}
    [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (ZMod (p i)) (Space (K i) (n i) (r i))]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (Space (K i) (n i) (r i))]
    {b : ∀ i, Basis (Fin (e i)) (ZMod (p i)) (K i)}
    (h : Nonunit.Visible Γ b) (hn : Num Γ n) (hr : Num Γ r)

abbrev put {p e n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Module (ZMod p) (Space K n r)] [IsScalarTower (ZMod p) K (Space K n r)]
    (b : Basis (Fin e) (ZMod p) K) (x : Space K n r) :=
  vector (ExtensionRows.tower b (basis K n r)) x

variable (x : ∀ i, Space (K i) (n i) (r i))
include h hn

include hr in
theorem pack (read : ∀ {β : Type} {Δ : Formula.Context β} {u : β → α}, Inclusion Γ Δ u →
    ∀ (j : ∀ i, Fin (r (u i))) (l : ∀ i, Fin (n (u i))),
    Num Δ (fun i => (j i).val) → Num Δ (fun i => (l i).val) →
    Word Δ (fun i => vector (b (u i)) (entry (x (u i)) (j i) (l i)))) :
    Word Γ (fun i => put (b i) (x i)) := by
  apply TowerReduction.assemble (fun i => basis (K i) (n i) (r i)) h.size (hr.mul hn)
  intro β Δ u inc t ht
  obtain ⟨hj,hl⟩ := TowerReduction.splitIndex (n := fun i => r (u i)) (hn.weaken inc) t ht
  exact (read inc (fun i => (finProdFinEquiv.symm (t i)).1)
    (fun i => (finProdFinEquiv.symm (t i)).2) hj hl).congr fun i =>
      congrArg (vector (b (u i))) (address (x (u i)) (t i))

theorem get (hx : Word Γ (fun i => put (b i) (x i)))
    (j : ∀ i, Fin (r i)) (l : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val))
    (hl : Num Γ (fun i => (l i).val)) :
    Word Γ (fun i => vector (b i) (entry (x i) (j i) (l i))) :=
  (TowerReduction.extract (fun i => basis (K i) (n i) (r i)) h.size x hx
    (fun i => finProdFinEquiv (j i,l i)) (hl.add (hn.mul hj))).congr fun i =>
      congrArg (vector (b i)) (coordinate (x i) (j i) (l i))

end Stacks

end GI.LogSquared.FrameRAM
end
