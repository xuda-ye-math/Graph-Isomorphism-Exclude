module

public import Isomorphism.First.Enumeration.Mixed.Atoms.Read
public import Isomorphism.First.Enumeration.Mixed.Roster.Wire

@[expose] public section

/-!
# A canonical preimage and an ordered list of distinct slot readings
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


open GI.RAM.First.Quartic.Inflation.Affine.Mixed

variable (a : z.Small)

abbrev SlotValue := (z.smallGroup a).L

def catalog : FirstToken.Catalog (C.slotFix a.val) (z.SlotValue a) where
  words := C.activeRepresentatives a.val
  token := z.smallToken a
  full x := by rw [z.smallToken_roster]; exact (z.smallGroup a).full x

abbrev preimage (x : z.SlotValue a) := (z.catalog a).representative x

theorem preimage_eq (x : z.SlotValue a) :
    z.smallToken a (z.preimage a x) = some x :=
  (z.catalog a).representative_read x

abbrev keyOf (x : z.SlotValue a) := (z.catalog a).key x

abbrev items := (z.smallGroup a).roster.dedup

theorem items_full (x : z.SlotValue a) : x ∈ z.items a :=
  List.mem_dedup.mpr ((z.smallGroup a).full x)

theorem items_distinct : (z.items a).Nodup := List.nodup_dedup _

theorem plain_equal (h : ¬ C.needsLetters a.val) (g k : C.slotFix a.val) :
    g * k⁻¹ ∈ (ProjectiveImage.image (C.activeMotion a.val)).ker ↔
      z.smallToken a g = z.smallToken a k := by
  rw [z.smallToken_plain a g k h,← mul_inv_eq_one,← map_inv,← map_mul]
  exact C.fixed_iff _ _

end GI.Vector.Affine.Frame.Chief.AtomRow

end
