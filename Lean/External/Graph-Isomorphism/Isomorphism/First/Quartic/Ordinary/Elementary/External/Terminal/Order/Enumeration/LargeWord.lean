module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Route
public import Isomorphism.First.Enumeration.Mixed.Roster.First
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.LetterTarget

@[expose] public section

/-!
# Choosing a stationary word at a large slot

Every formal reading occurs in the scanned list of representatives.
Using the first matching reading fixes the word independently of any
choices in the proof of surjectivity.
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

def bigCatalog (j : z.Big) : FirstToken.Catalog (C.slotFix j.val) (formal (z.labels j) (z.J j)) :=
  ⟨C.activeRepresentatives j.val,z.token j.val (z.compressed j),z.atomList_full j.val (z.compressed j)⟩

variable (w : z.table.AmbientAt) (j : z.Big)

def bigWord := (z.bigCatalog j).representative (z.bigValue w j)

theorem bigWord_ok : z.token j.val (z.compressed j) (z.bigWord w j) = some (z.bigValue w j) :=
  (z.bigCatalog j).representative_read (z.bigValue w j)

abbrev tupleAt := readProduct z.labels z.table w j

theorem bigWord_test (g : C.slotFix j.val) :
    z.token j.val (z.compressed j) g = some (z.bigValue w j) ↔
      (∀ x, pattern (z.labels j) (C.letterPerm j.val z.main (z.compressed j) g x) =
        pattern (z.labels j) x) ∧
      Atoms.readsTuple (z.labels j) (z.tupleAt w j) (C.letterPerm j.val z.main (z.compressed j) g) := by
  rw [z.token_spec]
  constructor
  · rintro ⟨k,hk,he⟩
    rw [hk]
    exact ⟨k.property.2,(Atoms.tuple_iff _ _ _ (z.hJ j) k).mp he⟩
  · rintro ⟨hk,he⟩
    let k : stabilizer (z.labels j) (z.J j) :=
      ⟨_,⟨g,rfl⟩,hk⟩
    exact ⟨k,rfl,(Atoms.tuple_iff _ _ _ (z.hJ j) k).mpr he⟩

end GI.Vector.Affine.Frame.Chief.AtomRow
