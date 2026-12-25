module

public import GIReduce.Bound.Ordinary.TopPrincipal.Alternating.Comparison

@[expose] public section

/-! # A whole slot carries the uncompressed operator in the quotient basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates

open GI.Vector.Coordinates GI.Vector.Affine.Frame
variable {F H U : Type} [Field F] [Group H] [AddCommGroup U] [Module F U]
    {P : Prop} {S : P → Alternating.Slot F U}
    (D : Optional P S) (a : Fin 4 → D.pieces.I) (hn : ¬P)
    (R : Normalized F H (FourthPower.Space F U))

theorem whole_quotient (g : H) (v : FourthPower.Space F U) :
    D.pieces.four.q a (R.act g v) =
      (D.plainAction a hn R).act g (D.pieces.four.q a v) := by
  apply (D.uncompressed a hn).injective
  rw [Optional.plainAction,Normalized.reframe_apply,D.uncompressed_eq,D.uncompressed_eq]

end GI.LogSquared.Coordinates
end
