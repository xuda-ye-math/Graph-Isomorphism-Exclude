module

public import Isomorphism.LogSquared.FrameRAM.ColumnScale

@[expose] public section

/-! # The installed local action from an ambient twist and a band generator -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue Multiplicity.via Multiplicity.tower
variable [∀ i, Finite (A i)] {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    (H : ∀ i, Motion.Law (M i).action.twist (N i))
    (h : Visible Γ d)
    (a : Nonunit.Visible Γ (fun i => (d i).algebra))
    {j : ∀ i, Index (reducedBasis (d i).algebra)} (hj : Num Γ (fun i => (j i).val))
include h a hj

variable (g : ∀ i, (presentation (d i).algebra (H i)).localGroup
    (slot (d i).algebra (H i) (j i)))
    (hg : Action Γ d (fun i => (g i).val))
    (twist : ∀ v : ∀ i, A i, Word Γ (fun i => vector (d i).algebra (v i)) →
      Word Γ (fun i => vector (d i).algebra ((M i).action.twist (g i).val (v i))))
    (r l : ∀ i, Fin (((d i).chart (H i)).copies (slot (d i).algebra (H i) (j i))))
    (hr : Num Γ (fun i => (r i).val)) (hl : Num Γ (fun i => (l i).val))
include hg twist hr hl

theorem Visible.localEntry : Word Γ (fun i =>
    vector (Reduction.scalars (d i).algebra (H i) (j i))
      ((Multiplicity.representation (M i) (presentation (d i).algebra (H i))
        (d i).basis (slot (d i).algebra (H i) (j i))).act (g i) (Pi.single (r i) 1) (l i))) :=
  actionEntry (M := M) (P := fun i => presentation (d i).algebra (H i))
    (d := d) (h.atSlot H a hj) g hg
    (Reduction.readColumn (U := fun i => bandAction (M i)) a hj H
      (fun i => (d i).chart (H i)) g twist) r l hr hl

end Bands

end GI.LogSquared.FrameRAM
end
