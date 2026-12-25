module

public import Isomorphism.LogSquared.FrameRAM.ColumnEntry

@[expose] public section

/-! # Compute the rank and every basis entry for a comparison in the installed array chart -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
namespace Multiplicity
open Blocks Blocks.Motion Blocks.Sections
attribute [local instance] via tower
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    {P : ∀ i, Motion.Presentation (p i) (M i).action.twist (N i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (Motion.band (M i))}
    {j : ∀ i, Fin (P i).n} {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) ((P i).D.K (j i))}
    (h : Cells Γ (Z := fun i => Motion.band (M i))
      (fun i => (P i).D.K) (fun i => (P i).d) b j c)
    (X : ∀ i, Submodule (A i) (Motion.band (M i))) (xs : ∀ i, List (Motion.band (M i)))
    (hs : ∀ i, rowSpan (ZMod (p i)) (xs i) = (X i).restrictScalars (ZMod (p i)))
    (hw : Word Γ (fun i => matrix (b i) (xs i)))
include h hs hw

theorem rank : Num Γ (fun i => (realizeOn (M i) (P i) (b i)).rank (j i) (X i)) :=
  (h.visible.selectedCount xs hw).congr fun i => size (M i) (P i) (b i) (j i) (X i) (xs i) (hs i)

variable {r : α → ℕ} (e : ∀ i, (realizeOn (M i) (P i) (b i)).rank (j i) (X i) = r i)
    (t : ∀ i, Fin (r i)) (ht : Num Γ (fun i => (t i).val))
    (l : ∀ i, Fin ((realizeOn (M i) (P i) (b i)).copies (j i)))
    (hl : Num Γ (fun i => (l i).val))
include ht hl

theorem frameEntry :
    Word Γ (fun i => vector (c i)
      ((frameBasis (M i) (P i) (b i) (j i) (X i) (xs i) (hs i) (e i) (t i)).val (l i))) := by
  let q := fun i => (t i).cast ((size (M i) (P i) (b i) (j i) (X i) (xs i) (hs i)).trans (e i)).symm
  apply (h.visible.selectedEntry xs hw q ht l hl).congr
  intro i
  rw [frameBasis_apply]
  rfl

end Multiplicity

end GI.LogSquared.FrameRAM
end
