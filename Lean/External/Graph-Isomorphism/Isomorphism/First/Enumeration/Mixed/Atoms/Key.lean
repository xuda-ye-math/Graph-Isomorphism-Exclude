module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Positions
public import Isomorphism.First.Enumeration.Mixed.Atoms.Kept
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Address

@[expose] public section

/-!
# Recovering a slot and a letter from a numbered position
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

abbrev Address := z.Small ⊕ (Σ b, LetterType z.labels b)

def original : z.Address → C.activeSlots
  | .inl i => i.val
  | .inr t => t.1.1.val

def offset : z.Address → ℕ
  | .inl _ => 0
  | .inr t => t.2.val.val + 1

def address (a : z.Address) :=
  (C.activeRank (z.original a)).val + C.activeRows.length * z.offset a

theorem address_rank (a : z.Address) :
    z.address a % C.activeRows.length = (C.activeRank (z.original a)).val := by
  rw [address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Fin.isLt _)]

theorem address_offset (a : z.Address) : z.address a / C.activeRows.length = z.offset a := by
  have e := (C.activeRank (z.original a)).isLt
  rw [address,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt e),Nat.div_eq_of_lt e,zero_add]

abbrev letter (j : z.Big) (a : RetainedLetters (z.labels j)) : z.Address :=
  .inr ⟨⟨j,a.1⟩,a.2⟩

theorem address_injective : Function.Injective z.address := by
  intro a b e
  have hs : z.original a = z.original b := C.activeRank.injective (Fin.ext
    ((z.address_rank a).symm.trans ((congrArg (· % C.activeRows.length) e).trans
      (z.address_rank b))))
  have ho : z.offset a = z.offset b := (z.address_offset a).symm.trans
    ((congrArg (· / C.activeRows.length) e).trans (z.address_offset b))
  rcases a with a|⟨⟨i,c⟩,x⟩ <;> rcases b with b|⟨⟨j,d⟩,y⟩
  · exact congrArg Sum.inl (Subtype.ext hs)
  · exact (Nat.succ_ne_zero _ ho.symm).elim
  · exact (Nat.succ_ne_zero _ ho).elim
  · have t : i = j := Subtype.ext hs
    subst j
    have h : (⟨c,x⟩ : RetainedLetters (z.labels i)) = ⟨d,y⟩ :=
      GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms.unique _
        _ _ (Fin.ext (Nat.succ.inj ho))
    exact congrArg (z.letter i) h

theorem offset_zero (a : z.Address) : z.offset a = 0 ↔ ∃ i, a = .inl i := by
  cases a <;> simp [offset]

end GI.Vector.Affine.Frame.Chief.AtomRow

end
