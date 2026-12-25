module

public import GIReduce.LogSquared.Coordinates.ObservedValue
public import GIReduce.LogSquared.Coordinates.ProjectionLetter
public import GIReduce.LogSquared.Coordinates.OrderedLetters

@[expose] public section

/-! # Unmarked letters stay fixed in the numbered recovery -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.Vector.Source GI.Vector.Coordinates
open scoped _root_.Classical
namespace Row
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}
    [Nontrivial N.V] [DecidableEq P] (R : Row C)
    (t : ∀ j, Atoms.Product (R.labels j))
    (j : R.Big)

abbrev observedLetters :=
  R.split.observeAt R.labels R.J R.full j t

abbrev recovered :=
  (R.recoverLetters j.val (R.compressed j) (R.observedLetters t j)).val

theorem recovered_plain :
    R.recovered t j =
      Atoms.plain (R.labels j) (Atoms.fill (R.labels j) (t j),1) :=
  ExactAction.recover_product (R.labels j) (t j) (List.finRange _)

theorem unmarked (x : letters C j.val (R.compressed j)) (hx : R.letterAt j x = none) :
    R.recovered t j x = x := by
  rw [R.recovered_plain]
  by_cases h : Atoms.pattern (R.labels j) x ≠ fun _ => false
  · let c : Atoms.Color := ⟨_,h⟩
    have hk : ¬5 ≤ Fintype.card (Atoms.Atom (R.labels j) c) := by
      intro k
      have w := R.letterAt_self ⟨j,⟨c,k⟩⟩ ⟨x,rfl⟩
      cases hx.symm.trans w
    refine (Atoms.plain_atom (R.labels j) _ c ⟨x,rfl⟩).trans ?_
    dsimp only [Atoms.fill]
    rw [dite_eq_right hk]
    rfl
  exact Atoms.plain_out _ _ _ (fun hx => h ((Atoms.mem_letters _ _).mp hx))

end Row
end GI.LogSquared.Coordinates.Native
end
