module

public import Isomorphism.SingleExponential.Chief.Atoms.Even
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.LargeWord
public import GITheory.Bound.Intersection.ComputedLifts

@[expose] public section

/-!
# Lifting a large reading by a paired stabilizer chain
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief.AtomRow

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule
attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}
    (z : C.AtomRow)

open GI.Faithful

variable (w : z.table.AmbientAt) (j : z.Big)

abbrev targetPerm := Atoms.extendTuple (z.labels j) (z.tupleAt w j)

abbrev largeLift : C.slotFix j.val :=
  Lifts.preimage (N.numbered.toPerm.comp (C.slotFix j.val).subtype) (MonoidHom.id _)
    (C.letterPerm j.val z.main (z.compressed j)) (C.activeGenerators j.val) (z.targetPerm w j)

theorem largeLift_eq :
    C.letterPerm j.val z.main (z.compressed j) (z.largeLift w j) = z.targetPerm w j := by
  let π := C.letterPerm j.val z.main (z.compressed j)
  have h : z.targetPerm w j ∈ (listGroup (C.activeGenerators j.val)).map π := by
    rw [C.activeGenerators_top,← MonoidHom.range_eq_map]
    exact z.hJ j (Atoms.extendTuple_even _ _)
  exact (Lifts.preimage_spec (N.numbered.toPerm.comp (C.slotFix j.val).subtype) (MonoidHom.id _)
    (fun _ _ he => Subtype.ext (N.numberedDomain.faithful he))
    Function.injective_id π _ _ h).2

theorem largeLift_ok :
    z.token j.val (z.compressed j) (z.largeLift w j) = some (z.bigValue w j) := by
  apply (z.bigWord_test w j _).mpr
  rw [z.largeLift_eq]
  exact ⟨plain_preserves _ _,Perm.mem_alternatingGroup.mp (Atoms.extendTuple_even _ _),
    fun x _ => Atoms.extendTuple_apply _ _ x⟩

end GI.Vector.Affine.Frame.Chief.AtomRow
