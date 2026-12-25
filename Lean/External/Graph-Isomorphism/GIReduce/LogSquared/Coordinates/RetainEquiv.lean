module

public import GIReduce.LogSquared.Coordinates.Retention
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Fixed

@[expose] public section

/-!
# The retained quotient at a stationary coordinate
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
namespace Combine
variable (A B : Pieces E V) (u : Bool) (ha : Nonempty A.I) (hb : Nonempty B.I)
    (a : (attach A B u ha hb).I)

def keep (h : u = false) : (attach A B u ha hb).W a ≃ₗ[E] A.W a.1 := by
  subst u
  exact LinearEquiv.refl _ _

theorem keep_apply (h : u = false) (v : V) :
    keep A B u ha hb a h ((attach A B u ha hb).q a v) = A.q a.1 v := by
  subst u
  rfl

end Combine

namespace Refinement
variable {G : Type} [Group G] {ρ : LinearRight E G V} {D : Decomposition ρ}
    [DecidableEq E] (R : Refinement D) (S : D.Scheme)
    (hd : 0 < finrank E V) (a : Pieces.Label (R.scheme S hd).pieces) (x : D.X) (hx : R.tables x = none)

def keep (hx : R.tables x = none) :
    (R.scheme S hd).Slot a x ≃ₗ[E] S.Slot (R.prior S hd a) x :=
  let _ := slot_nontrivial hd D x
  Combine.keep (S.pieces x) (R.extra x) (R.tables x).isSome
    (Combine.inhabited _) (Combine.inhabited _) (a x) (by rw [hx]; rfl)

theorem keep_apply (v : D.V x) :
    R.keep S hd a x hx (((R.scheme S hd).pieces x).q (a x) v) =
      (S.pieces x).q (R.prior S hd a x) v :=
  let _ := slot_nontrivial hd D x
  Combine.keep_apply (S.pieces x) (R.extra x) (R.tables x).isSome
    (Combine.inhabited _) (Combine.inhabited _) (a x) (by rw [hx]; rfl) v

end Refinement
end

end GI.LogSquared.Coordinates

