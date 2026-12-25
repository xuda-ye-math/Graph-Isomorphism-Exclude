module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Token

@[expose] public section

/-!
# Reading equality and definedness before changing the slot group
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief.AtomRow

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}
    (z : C.AtomRow)

variable (j : z.Small) (g t : C.slotFix j.val)

theorem smallToken_same (h : C.needsLetters j.val) :
    z.smallToken j g = z.smallToken j t ↔ z.token j.val h g = z.token j.val h t :=
  ((z.reader j).same g t).trans (dite_eq_left h).to_iff

theorem smallToken_isSome (h : C.needsLetters j.val) :
    (z.smallToken j g).isSome = (z.token j.val h g).isSome :=
  ((z.reader j).defined g).trans (dite_eq_left h)

theorem smallToken_plain (h : ¬ C.needsLetters j.val) :
    z.smallToken j g = z.smallToken j t ↔ C.movingAut j.val g = C.movingAut j.val t :=
  ((z.reader j).same g t).trans (dite_eq_right h).to_iff

theorem smallToken_plain_isSome (h : ¬ C.needsLetters j.val) :
    (z.smallToken j g).isSome = true :=
  ((z.reader j).defined g).trans (dite_eq_right h)

end GI.Vector.Affine.Frame.Chief.AtomRow

end
