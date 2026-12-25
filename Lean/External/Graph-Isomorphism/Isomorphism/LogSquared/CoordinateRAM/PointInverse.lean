module

public import Isomorphism.LogSquared.CoordinateRAM.PointOrigin

@[expose] public section

/-! # The inverse outer motion has one slot lookup and at most one letter lookup -/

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

abbrev back (x : R.Rows c main O) := (R.actual c main O D g).val.outer⁻¹ x

theorem back_root (x : R.Rows c main O) :
    root R c main O (back R c main O D g x) =
      C.activePerm g.val.val⁻¹ (root R c main O x) := by
  rcases x with x|⟨b,x⟩
  · rw [back,backward,← map_inv]
    exact R.underlying_perm c main O g⁻¹ x
  · rw [back,marked]
    exact (mark_fixed R c main O g⁻¹ b.1).symm

theorem back_zero (x : R.Rows c main O) (h : number R c main O x = 0) :
    number R c main O (back R c main O D g x) = 0 := by
  cases x with
  | inl x => rw [back,backward]; rfl
  | inr x => exact (Nat.succ_ne_zero _ h).elim

theorem back_positive (x : R.Rows c main O) (h : number R c main O x ≠ 0) :
    let a := root R c main O x
    ∃ (hc : compress C a) (hf : C.activePerm g.val.val a = a) (v : Native.letters C a hc),
      number R c main O x = v.val+1 ∧
      number R c main O (back R c main O D g x) =
        (letterMove C g.val.val a a hf hc hc v).val+1 := by
  rcases x with x|⟨b,x⟩
  · exact (h rfl).elim
  refine ⟨R.compressed b.1,mark_fixed R c main O g b.1,x.val,rfl,?_⟩
  rw [back,marked]
  exact congrArg (fun z => z.val+1) (mark_move R c main O g b x)

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
