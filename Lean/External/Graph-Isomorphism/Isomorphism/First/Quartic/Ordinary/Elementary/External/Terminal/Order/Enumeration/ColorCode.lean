module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Route
public import Isomorphism.First.Enumeration.Mixed.Atoms.Key

@[expose] public section

/-!
# Reading a color as a slot and four bits

For an ordinary position the slot is its orbit representative and all
bits vanish. For a retained letter the original slot and its nonzero
membership pattern determine the atom.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief.AtomRow

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule
attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}
    (z : C.AtomRow)

def colorCode : z.orbit.Rep ⊕ Key z.labels → C.activeSlots × (Fin 4 → Bool)
  | .inl a => ((z.orbit.embed a).val,fun _ => false)
  | .inr b => (b.1.val,b.2.val.val)

theorem colorCode_injective : Function.Injective z.colorCode := by
  intro a b e
  rcases a with u | ⟨j,t⟩ <;> rcases b with v | ⟨k,s⟩
  · exact congrArg Sum.inl (z.orbit.embed.injective (Subtype.ext (congrArg Prod.fst e)))
  · exact (s.val.property (congrArg Prod.snd e).symm).elim
  · exact (t.val.property (congrArg Prod.snd e)).elim
  have hj : j = k := Subtype.ext (congrArg Prod.fst e)
  subst k
  have ht : t = s := Subtype.ext (Subtype.ext (congrArg Prod.snd e))
  subst s
  rfl

abbrev colorSlot (a : z.Address) := (z.colorCode (z.table.color a)).1
abbrev colorBit (a : z.Address) := (z.colorCode (z.table.color a)).2

theorem color_iff (a b : z.Address) :
    z.table.color a = z.table.color b ↔
      z.colorSlot a = z.colorSlot b ∧ ∀ k, (z.colorBit a k = true ↔ z.colorBit b k = true) := by
  refine z.colorCode_injective.eq_iff.symm.trans ?_
  rw [Prod.ext_iff]
  apply and_congr_right
  intro _
  exact funext_iff.trans (forall_congr' fun _ => Bool.eq_iff_iff)

abbrev letterColor : z.orbit.Rep ⊕ Key z.labels → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

theorem letter_iff (a : z.Address) : z.letterColor (z.table.color a) ↔ z.offset a ≠ 0 := by
  cases a with
  | inl _ => exact iff_of_false (Bool.false_ne_true) (not_not.mpr rfl)
  | inr _ => exact iff_of_true rfl (Nat.succ_ne_zero _)

theorem pattern_eq (j : z.Big) (t : RetainedLetters (z.labels j)) (k : Fin 4) :
    t.2.val ∈ z.labels j k ↔ z.colorBit (z.letter j t) k = true := by
  exact (decide_eq_true_iff).symm.trans (congrArg (· = true) (congrFun t.2.property k)).to_iff

end GI.Vector.Affine.Frame.Chief.AtomRow
