module

public import Isomorphism.LogSquared.CoordinateRAM.PointFiber

@[expose] public section

/-! # Keep the row index when changing to an orbit representative -/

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

theorem mapped_rank {U V W : Type} (s : List U) (t : List V)
    (f : U → W) (g : V → W) (h : s.map f = t.map g) (i : Fin s.length) :
    ∃ j : Fin t.length, j.val = i.val ∧ f (s.get i) = g (t.get j) := by
  have l : s.length = t.length := (List.length_map _).symm.trans
    ((congrArg List.length h).trans (List.length_map _))
  refine ⟨Fin.cast l i,rfl,?_⟩
  have a : i.val < (s.map f).length := by rw [List.length_map]; exact i.isLt
  have b : i.val < (t.map g).length := h ▸ a
  have e : (s.map f)[i.val] = (t.map g)[i.val] := by simp only [h]
  simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] using e

theorem at_kind (x : R.Blocks c main O) (j : D.Rep) (e : D.kind x = j)
    (i : Fin (fiber R c main O D (.inl x)).length) :
    ∃ k : Fin (localValues R c main O (D.embed j)).length,
      k.val = i.val ∧ ((fiber R c main O D (.inl x)).get i).val =
        OrbitTable.insert D (R.Local c main O) j ((localValues R c main O (D.embed j)).get k) := by
  subst j
  exact mapped_rank _ _ _ _ (block_fiber R c main O D x) i

omit [Fintype (Whole C c main O)] in
theorem kind_matches (g : R.here c main O) (x y : R.Blocks c main O)
    (he : (R.blockPerm c main O g)⁻¹ x = y) : D.kind x = D.kind y := by
  subst y
  rw [← map_inv (R.blockPerm c main O),D.kind_stable]

omit [Fintype (Whole C c main O)] in
theorem insert_product (j : D.Rep) (a b k : R.Local c main O (D.embed j)) :
    OrbitTable.insert D (R.Local c main O) j a * OrbitTable.insert D (R.Local c main O) j b =
      OrbitTable.insert D (R.Local c main O) j k ↔ a * b = k := by
  rw [← map_mul]
  exact (OrbitTable.injective _ _ _).eq_iff

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
