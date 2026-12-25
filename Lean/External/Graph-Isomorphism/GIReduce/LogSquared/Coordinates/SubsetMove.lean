module

public import GIReduce.LogSquared.Coordinates.SubsetAt
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Comparison

@[expose] public section

/-! # The compressed comparison consists of four transported subsets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)


namespace Physical
variable (c : CoverFacts) (main : GI.CFSG)


variable (r s : Row C c main) (g : N.G) (a : C.activeSlots)

def agreesOn (ha : compress C a) (j : Fin 4) :=
  let hb := (stable C a g).mpr ha
  ∀ v : letters C (C.activePerm g a) hb,
    v ∈ retained C c main r (C.activePerm g a) hb j ↔
      letterMove C g a _ rfl ha hb v ∈ retained C c main s a ha j

theorem compressed (ha : compress C a) :
    moves C c main r s g a ↔ ∀ j, agreesOn C c main r s g a ha j := by
  let L := row C c main (label C c main r)
  let R := row C c main (label C c main s)
  have ht := (simpleSlots C).point_test L.label R.label g a
  constructor
  · intro he
    exact ht.mp (congrArg Prod.fst he) ha
  intro h
  apply Prod.ext
  · exact ht.mpr (fun _ => h)
  let _ := C.fieldEquality
  have hs : Subsingleton (choice ((refined C c main).rows a)).I := by
    rw [(refined C c main).keep a ha]
    change Subsingleton Unit
    infer_instance
  exact hs.elim _ _

end Physical

end GI.LogSquared.Coordinates.Native
end
