module

public import Isomorphism.LogSquared.CoordinateRAM.PointRanks

@[expose] public section

/-! # Test a product in one local group without writing the ambient direct product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)
    [Fintype (Whole C c main O)] (D : SlotOrbit (R.blockPerm c main O))

variable (g : R.here c main O)

abbrev atRow (x : R.Rows c main O) (i : Fin (fiber R c main O D x).length) :=
  ((fiber R c main O D x).get i).val

abbrev step (y : R.Blocks c main O) :=
  R.localRead c main O _ (D.transitions.step _ g y rfl)

set_option maxHeartbeats 700000 in
theorem test_block (x y : R.Blocks c main O) (he : (R.blockPerm c main O g)⁻¹ x = y)
    (i : Fin (fiber R c main O D (.inl x)).length)
    (j : Fin (fiber R c main O D (.inl y)).length) :
    let l := localValues R c main O (D.embed (D.kind y))
    ∃ k m : Fin l.length, k.val = i.val ∧ m.val = j.val ∧
      (atRow R c main O D (.inl x) i * (R.actual c main O D g).val.base (.inl x) =
        atRow R c main O D (.inl y) j ↔ l.get k * step R c main O D g y = l.get m) := by
  obtain ⟨k,hk,a⟩ := at_kind R c main O D x (D.kind y) (kind_matches R c main O D g x y he) i
  obtain ⟨m,hm,b⟩ := at_kind R c main O D y (D.kind y) rfl j
  refine ⟨k,m,hk,hm,?_⟩
  unfold atRow
  rw [a,b,transition R c main O D g x y he]
  exact insert_product R c main O D (D.kind y) _ _ _

theorem test_letter (x y : R.Marked)
    (i : Fin (fiber R c main O D (.inr x)).length)
    (j : Fin (fiber R c main O D (.inr y)).length) :
    atRow R c main O D (.inr x) i * (R.actual c main O D g).val.base (.inr x) =
      atRow R c main O D (.inr y) j := by
  unfold atRow
  rw [letter_value R c main O D x,letter_value R c main O D y,trivial,one_mul]

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
