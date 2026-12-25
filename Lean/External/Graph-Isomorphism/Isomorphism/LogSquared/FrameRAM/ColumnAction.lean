module

public import Isomorphism.LogSquared.FrameRAM.ColumnMotion

@[expose] public section

/-! # Evaluate the projective action entry from the band action and the selected column -/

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
attribute [local instance] Multiplicity.via Multiplicity.tower
variable {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    {P : ∀ i, Motion.Presentation (p i) (M i).action.twist (N i)}
    {j : ∀ i, Fin (P i).n} {k : α → ℕ}
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) ((P i).D.K (j i))}
    (h : Multiplicity.Cells Γ (Z := fun i => Motion.band (M i))
      (fun i => (P i).D.K) (fun i => (P i).d) (fun i => (d i).basis) j c)
    (g : ∀ i, (P i).localGroup (j i))
    (hg : Action Γ d (fun i => (g i).val))
    (hu : Num Γ (fun i => (Adjust.column
      ((Multiplicity.realizeOn (M i) (P i) (d i).basis).twisted (j i)) 0 (g i)).val))
    (r l : ∀ i, Fin ((Multiplicity.realizeOn (M i) (P i) (d i).basis).copies (j i)))
    (hr : Num Γ (fun i => (r i).val)) (hl : Num Γ (fun i => (l i).val))
include h hg hu hr hl

theorem actionEntry : Word Γ (fun i => vector (c i)
    ((Multiplicity.representation (M i) (P i) (d i).basis (j i)).act
      (g i) (Pi.single (r i) 1) (l i))) := by
  let x := fun i => (Multiplicity.native (P i).D.K (P i).d (Motion.band (M i)) (j i)
    (d i).basis (r i)).val
  let y := fun i => (bandAction (M i)).act (g i).val (x i)
  let u := fun i => Adjust.column
    ((Multiplicity.realizeOn (M i) (P i) (d i).basis).twisted (j i)) 0 (g i)
  have hy := hg x (h.visible.point r hr)
  apply (h.entry y hy l u hl hu).congr
  intro i
  exact congrArg (vector (c i)) (Multiplicity.motion_entry (M i) (P i)
    (d i).basis (j i) (g i) (r i) (l i)).symm

end Bands

end GI.LogSquared.FrameRAM
end
