module

public import Isomorphism.LogSquared.CoordinateRAM.PointNative

@[expose] public section

/-! # The inverse motion uses the transition at the destination block -/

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

theorem forward (x : R.Blocks c main O) :
    (R.actual c main O D g).val.outer (.inl x) = .inl (R.blockPerm c main O g x) := rfl

theorem backward (x : R.Blocks c main O) :
    (R.actual c main O D g).val.outer⁻¹ (.inl x) =
      .inl ((R.blockPerm c main O g)⁻¹ x) := by
  have f := forward R c main O D g⁻¹ x
  rw [map_inv (R.actual c main O D),map_inv (R.blockPerm c main O)] at f
  exact f

theorem marked (b : Atoms.Key R.labels) (x : Atoms.LetterType R.labels b) :
    (R.actual c main O D g).val.outer⁻¹ (.inr ⟨b,x⟩) =
      .inr ⟨b,(R.atom c main O b g).val⁻¹ x⟩ := by
  have f : (R.actual c main O D g⁻¹).val.outer (.inr ⟨b,x⟩) =
      .inr ⟨b,(R.atom c main O b g⁻¹).val x⟩ := rfl
  rw [map_inv,map_inv] at f
  exact f

theorem transition (x y : R.Blocks c main O) (he : (R.blockPerm c main O g)⁻¹ x = y) :
    (R.actual c main O D g).val.base (.inl x) =
      OrbitTable.insert D (R.Local c main O) (D.kind y)
        (R.localRead c main O _ (D.transitions.step _ g y rfl)) := by
  have f : R.blockPerm c main O g y = x := by
    rw [← he,Equiv.Perm.inv_def,Equiv.apply_symm_apply]
  rw [← f]
  exact R.local_actual c main O D g y

theorem trivial (x : R.Marked) : (R.actual c main O D g).val.base (.inr x) = 1 := rfl

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
