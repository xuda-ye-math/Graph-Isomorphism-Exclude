module

public import Isomorphism.LogSquared.FrameRAM.ColumnEnds

@[expose] public section

/-! # Test all three ambient dimensions and the two endpoint ranks before issuing a call -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Blocks GI.RAM.First.Quartic.LabelScheme
namespace Bands
variable {I : α → Type} {B : ∀ i, Shape (I i)} {j k : ∀ i, I i}

structure Sizes (Γ : Formula.Context α) (B : ∀ i, Shape (I i)) (j : ∀ i, I i) : Prop where
  copies : Num Γ (fun i => (B i).copies (j i))
  width : Num Γ (fun i => (B i).width (j i))
  degree : Num Γ (fun i => (B i).degree (j i))
  left : Num Γ (fun i => (B i).left (j i))
  right : Num Γ (fun i => (B i).right (j i))

theorem Sizes.run (h : Sizes Γ B j) (v : Sizes Γ B k) :
    Num Γ (fun i => bit ((B i).run (j i) (k i) = true)) := by
  apply (bit_and (bit_eq_num h.copies v.copies) (bit_and (bit_eq_num h.width v.width)
    (bit_and (bit_eq_num h.degree v.degree) (bit_and (bit_eq_num h.left v.right)
      (bit_not (bit_isZero h.left)))))).congr
  intro i
  simp only [Shape.run,decide_eq_true_eq,Nat.pos_iff_ne_zero]

theorem Sizes.child (h : Sizes Γ B j) : Num Γ (fun i => (B i).child (j i)) :=
  (h.copies.mul h.left).mul h.degree

end Bands

end GI.LogSquared.FrameRAM
end
