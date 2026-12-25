module

public import GIReduce.LogSquared.Coordinates.FormalValue

@[expose] public section

/-! # Reading a selected quadruple through its original projection -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native.ExactAction

open GI.Vector.Coordinates Equiv GI.Vector.Source.Atoms GI.Vector.Affine.Frame
variable {F U : Type} [Field F] [AddCommGroup U] [Module F U]

open Alternating.Slot

variable {P : Prop} {S : P → Alternating.Slot F U}
    (D : Optional P S) (h : P) (a : Fin 4 → D.pieces.I)
    {J : Subgroup (Perm (S h).Ω)} (L : (S h).Extension J)
    (s : formal (sets (D.selected h a)) J → stabilizer (sets (D.selected h a)) J)
    (hs : Function.RightInverse s (toFormal (sets (D.selected h a)) J))

theorem port (x : formal (sets (D.selected h a)) J) (hx : x ≠ 1) (z : FourthPower.Space F U) :
    (D.atomicAction h a L s hs).act x (D.pieces.four.q a z) =
      D.pieces.four.q a (fourth F (L.τ.act (original (D.selected h a) J (s x))) z) := by
  apply (D.fourEquiv h a).injective
  rw [Optional.atomicAction, Normalized.reframe_apply, D.fourEquiv_eq, D.fourEquiv_eq]
  exact project L _ s hs x hx z

end GI.LogSquared.Coordinates.Native.ExactAction
end
