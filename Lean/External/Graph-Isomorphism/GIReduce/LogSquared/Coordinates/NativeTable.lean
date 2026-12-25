module

public import GIReduce.LogSquared.Coordinates.NativeAction
public import GITheory.LogSquared.Models.Alternatives

@[expose] public section

/-!
# The table of a single factor from its original upper section
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open GI.Faithful.Enumeration

def generators : List (C.movingType i) :=
  (C.upperGenerators i).map (C.upperRead i)

theorem generated : listGroup (generators C i) = ⊤ := by
  rw [generators,listGroup_map,C.upperGenerators_top,
    Subgroup.map_top_of_surjective _ (C.upperRead_onto i)]

theorem short : (generators C i).length ≤ Fintype.card P ^ 2 := by
  rw [generators,List.length_map]
  exact C.upperGenerators_length i

def table : CoverTable (C.movingType i) :=
  let _ := C.factorEq i
  { rows := words (generators C i) (Nat.card (C.upperRead i).range)
    all := fun g => (complete (C.moving_card i).le _ g).mpr (by rw [generated]; trivial)
    unique := nodup _ _ }

theorem table_size (h : ¬ C.needsLetters i) :
    (table C i).rows.length ≤ 2 ^ Frame.Chief.letterCut d := by
  rw [CoverTable.length]
  exact le_of_not_gt h

def outcome : Option (Answer (table C i).rows.length) :=
  let _ := C.factorEq i
  Models.scan (table C i).rows

theorem outcome_some (c : CoverFacts) (main : GI.CFSG) {a}
    (he : outcome C i = some a) :
    let _ := C.factorEq i
    Ready (table C i).all a := by
  let _ := C.factorEq i
  exact success c main (table C i).all he

theorem outcome_none (main : GI.CFSG) (he : outcome C i = none) :
    Cheap (C.movingType i) ∨ GI.Simple.NaturalAlternating (C.movingType i) := by
  let _ := C.factorEq i
  exact miss main (table C i).all (table C i).length he

end Native
end

end GI.LogSquared.Coordinates

