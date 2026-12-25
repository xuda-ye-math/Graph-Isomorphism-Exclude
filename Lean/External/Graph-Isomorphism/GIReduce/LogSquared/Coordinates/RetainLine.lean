module

public import GIReduce.LogSquared.Coordinates.RetainEquiv

@[expose] public section

/-!
# A replaced quotient has precisely one field coordinate
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
namespace Combine
variable [DecidableEq E] (A : Pieces E V) (B : Option (LineTable E V))
    (ha : Nonempty A.I) (hb : Nonempty (choice B).I)

def line (a : (attach A (choice B) B.isSome ha hb).I) (h : B ≠ none) :
    (attach A (choice B) B.isSome ha hb).W a ≃ₗ[E] E := by
  cases B with
  | none => exact (h rfl).elim
  | some _ => exact LinearEquiv.refl _ _

end Combine

namespace Refinement
variable {G : Type} [Group G] {ρ : LinearRight E G V} {D : Decomposition ρ}
    [DecidableEq E] (R : Refinement D) (S : D.Scheme)
    (hd : 0 < finrank E V) (a : Pieces.Label (R.scheme S hd).pieces) (x : D.X) (hx : R.tables x = none)


def selectedLine (h : R.tables x ≠ none) :
    (R.scheme S hd).Slot a x ≃ₗ[E] E :=
  let _ := slot_nontrivial hd D x
  Combine.line (S.pieces x) (R.tables x) (Combine.inhabited _)
    (Combine.inhabited _) (a x) h

end Refinement
end

end GI.LogSquared.Coordinates

