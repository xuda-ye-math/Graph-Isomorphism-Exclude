module

public import GITheory.Group.Height.Outer.PSU.Matrix.Groups
public import GITheory.Group.Height.Outer.PSU.Matrix.Weyl
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# The ordered pair of opposite unitary root groups

The pair stabilizer preserves each root group separately. Its two
defining conditions are expressed as equalities of subgroup images.
-/

namespace GI.Height.OuterBudget.Unitary

open scoped Pointwise

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T) (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ)

def pair : Subgroup (MulAut T) :=
  MulAction.stabilizer (MulAut T) (root q) ⊓
    MulAction.stabilizer (MulAut T)
      ((root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom)

theorem mem_pair (b : MulAut T) :
    b ∈ pair q δ hd hs ↔
      (root q).map b.toMonoidHom = root q ∧
      ((root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom).map b.toMonoidHom =
        (root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom := Iff.rfl

end GI.Height.OuterBudget.Unitary
