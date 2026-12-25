module

public import GIReduce.LogSquared.Positions.BlockValueKernel
public import Isomorphism.LogSquared.FrameRAM.BandProjection
public import Isomorphism.SingleExponential.Auxiliary.Basis.Preserve

@[expose] public section

/-! # Flatten all coefficient relations on a candidate vector -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections
namespace Relations
variable {p m n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A W : α → Type} [∀ i, Ring (A i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Module (A i) (W i)]
    [∀ i, Module (ZMod (p i)) (W i)] [∀ i, IsScalarTower (ZMod (p i)) (A i) (W i)]
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (W i)}
    {l : ∀ i, List (A i)} {s : ∀ i, List (W i)}

theorem column (h : Shown Γ b) (v : ∀ i, W i)
    (hw : Word Γ (fun i => matrix (b i) ((l i).map fun x => x • v i))) :
    Word Γ (fun i => Elimination.row (CyclicValues.probes (axes (b i)) (l i)) (v i)) := by
  let cs := fun i => (axes (b i)).tests
  have f : Word Γ (fun i => Coeff.matrix (l i) (cs i) fun x g => g (x • v i)) := by
    apply hw.congr
    intro i
    rw [matrix,Elimination.rows,List.map_map]
    rfl
  apply (Operators.flatten l cs (fun i x g => g (x • v i)) h.width f).congr
  intro i
  rw [Elimination.row,Elimination.values,CyclicValues.probes,List.map_map]
  rfl

end Relations

end GI.LogSquared.FrameRAM
end
