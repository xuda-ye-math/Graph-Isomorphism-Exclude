module

public import GIReduce.LogSquared.Coordinates.LetterRecovery

@[expose] public section

/-! # Read every moved letter by a single forward lookup in the mixed board -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.Vector.Source GI.Vector.Coordinates GI.LogSquared.Models
namespace Row
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}
    [Nontrivial N.V] [DecidableEq P] (R : Row C)
    (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)
    (D : SlotOrbit (R.blockPerm c main O)) [Fintype (Whole C c main O)]
    (g : (R.mixedTable c main O D).layout.ambient)

abbrev part := Atoms.readProduct R.labels (R.mixedTable c main O D) g

def moveMark (x : R.Marked) : R.Marked :=
  ⟨x.1, (R.part c main O D g x.1.1 x.1.2).val x.2⟩

theorem forwardMark (x : R.Marked) :
    g.val.outer (.inr x) = .inr (R.moveMark c main O D g x) :=
  ExactAction.project_mark R.labels (R.mixedTable c main O D) g x.1.1 x.1.2 x.2

theorem recoveredMark (j : R.Big) (x : letters C j.val (R.compressed j)) (z : R.Marked)
    (hx : R.letterAt j x = some z) :
    (R.recovered (R.part c main O D g) j x).val =
      (R.moveMark c main O D g z).2.val.val := by
  unfold letterAt at hx
  split at hx
  · dsimp only at hx
    split at hx
    · rename_i h k
      cases hx
      let b : Atoms.Large (R.labels j) := ⟨⟨_,h⟩,k⟩
      exact congrArg Fin.val (ExactAction.project_value R.labels (R.mixedTable c main O D)
        g j b ⟨x,rfl⟩ (List.finRange _))
    · contradiction
  · contradiction

end Row
end GI.LogSquared.Coordinates.Native
end
