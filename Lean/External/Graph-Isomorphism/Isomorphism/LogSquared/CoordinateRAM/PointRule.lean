module

public import Isomorphism.LogSquared.CoordinateRAM.PointInverse

@[expose] public section

/-! # A row move is exactly a moved slot and a transported tag -/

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


def Change (g : N.G) (a : C.activeSlots) (s t : ℕ) : Prop :=
  (s = 0 → t = 0) ∧ (s ≠ 0 →
    ∃ (hc : compress C a) (hf : C.activePerm g a = a)
      (v : Native.letters C a hc), s = v.val+1 ∧
        t = (letterMove C g a a hf hc hc v).val+1)

def Match (g : N.G) (a b : C.activeSlots) (s u : ℕ) (P : Prop) : Prop :=
  ∃ t, Change (C := C) g a s t ∧ (P ↔ C.activePerm g⁻¹ a = b ∧ t = u)

theorem match_iff (g : R.here c main O) (x y : R.Rows c main O) :
    Match (C := C) g.val.val (root R c main O x) (root R c main O y)
      (number R c main O x) (number R c main O y) (back R c main O D g x = y) := by
  refine ⟨number R c main O (back R c main O D g x),
    ⟨back_zero R c main O D g x,back_positive R c main O D g x⟩,?_⟩
  rw [same_position R c main O,back_root]

theorem listed_match (s : List (R.here c main O)) (j : Fin (s.map (R.actual c main O D)).length)
    (x y : R.Rows c main O) :
    Match (C := C) (s.get (j.cast (List.length_map _))).val.val
      (root R c main O x) (root R c main O y) (number R c main O x) (number R c main O y)
      (((s.map (R.actual c main O D)).get j).val.outer⁻¹ x = y) := by
  have e := match_iff R c main O D (s.get (j.cast (List.length_map _))) x y
  simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast,back] using e

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
