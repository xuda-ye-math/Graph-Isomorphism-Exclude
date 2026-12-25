module

public import GIReduce.LogSquared.Positions.TreeCutCornerSplit

@[expose] public section

/-!
# Fields and split column spaces of a semisimple quotient
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]

structure RingFrame (F : Type) [Field F] where
  E : Type
  [field : Field E]
  [finite : Finite E]
  [base : Algebra F E]
  R : Type
  [addR : AddCommGroup R]
  [spaceR : Module E R]
  [dimR : FiniteDimensional E R]
  W : Type
  [addW : AddCommGroup W]
  [spaceW : Module E W]
  [dimW : FiniteDimensional E W]
  [positive : Nontrivial (R × W)]

attribute [instance] RingFrame.field RingFrame.finite RingFrame.base
  RingFrame.addR RingFrame.spaceR RingFrame.dimR RingFrame.addW RingFrame.spaceW
  RingFrame.dimW RingFrame.positive

abbrev frameEnd (b : RingFrame F) := columnRing b.E b.R b.W
def frameIdeal (b : RingFrame F) := cornerIdeal b.E b.R b.W

def matrixFlip (E : Type) [Field E] (d : ℕ) :
    Matrix (Fin d) (Fin d) E ≃+* (End E (Fin d → E))ᵐᵒᵖ :=
  (Matrix.transposeRingEquiv _ _).trans (RingEquiv.op Matrix.toLinAlgEquiv'.toRingEquiv)

theorem frame_one (F E : Type) [Field F] [Field E] [Finite E] [Algebra F E]
    (d : ℕ) [NeZero d] (I : Ideal (Matrix (Fin d) (Fin d) E)) :
    ∃ (b : RingFrame F) (f : Matrix (Fin d) (Fin d) E ≃+* frameEnd b),
      I.map f.toRingHom = frameIdeal b := by
  let g := matrixFlip E d
  obtain ⟨U,hu⟩ := ideal_image (I.map g.toRingHom)
  obtain ⟨D,h⟩ := exists_isCompl U
  let _ : Nontrivial (U × D) := (U.prodEquivOfIsCompl D h).surjective.nontrivial
  let b : RingFrame F := { E := E, R := U, W := D }
  refine ⟨b,g.trans (cornerChange U D h),?_⟩
  have he := corner_change_map U D h _ hu
  rw [Ideal.map_map] at he
  exact he

end Cut

end Mixed
end GI.LogSquared.Positions
end

