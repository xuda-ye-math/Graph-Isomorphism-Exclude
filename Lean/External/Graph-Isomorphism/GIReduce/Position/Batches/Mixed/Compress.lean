module

public import GIReduce.Position.Batches.Mixed.Reduced

@[expose] public section

/-!
# Keeping both generator lists short along a recursive path

The same faithful degree bounds the actual and ambient generator lists.
Compression follows the two Schreier scans and precedes the recursive
call. Thus the length bound does not multiply between levels.
-/

namespace GI.Position.Batches.Mixed.Presentation

open Tables

variable {G X L P : Type} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ}
  (R : Presentation A η P t) [DecidableEq G]

def actualEq : DecidableEq L :=
  let := A.ambientEq
  fun g h => decidable_of_iff (η g = η h) R.injective.eq_iff

variable [Fintype P] [DecidableEq P]

def compress : Presentation A η P t :=
  let := A.ambientEq
  let := R.actualEq
  let d := R.domain.restrict η R.injective
  {R with
    ambient := compressWith (Sift.fastMember R.domain.action R.domain.points) R.ambient
    ambient_top := (Sift.fastCompress_correct _ R.domain.injective _ R.domain.complete _).1.trans
      R.ambient_top
    actual := compressWith (Sift.fastMember d.action d.points) R.actual
    actual_top := (Sift.fastCompress_correct _ d.injective _ d.complete _).1.trans R.actual_top}

theorem compressed :
    R.compress.ambient.length ≤ Nat.card P * Nat.card P ∧
    R.compress.actual.length ≤ Nat.card P * Nat.card P := by
  let := A.ambientEq
  let := R.actualEq
  let d := R.domain.restrict η R.injective
  exact ⟨(Sift.fastCompress_correct _ R.domain.injective _ R.domain.complete _).2,
    (Sift.fastCompress_correct _ d.injective _ d.complete _).2⟩

variable [Finite L] (p : Roster ((subsets A.action).comap η)) (i : p.Index)

def child := (R.reduce p i).compress

theorem child_lengths :
    (R.child p i).ambient.length ≤ Nat.card P * Nat.card P ∧
    (R.child p i).actual.length ≤ Nat.card P * Nat.card P :=
  (R.reduce p i).compressed

theorem child_position_count :
    (R.child p i).positions.length + (p.atRow i).card ≤ Fintype.card X := by
  change (R.listed _).length + _ ≤ _
  rw [listed_length,Nat.card_eq_fintype_card]
  exact A.removed (p.atRow i)

end GI.Position.Batches.Mixed.Presentation
