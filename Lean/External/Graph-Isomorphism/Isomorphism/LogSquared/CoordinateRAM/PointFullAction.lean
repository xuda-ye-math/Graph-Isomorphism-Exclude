module

public import Isomorphism.LogSquared.CoordinateRAM.PointFullDomain

@[expose] public section

/-! # Faithful ordered permutation action before taking any quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

variable (a : PointBoard)

theorem full_length : a.points.length = a.coverDomain.length := by
  rw [← a.fullCells,← a.cells_eq,List.length_map,List.length_map]

theorem full_get (j : Fin a.points.length) :
    a.fullPoint (a.atIndex j) = a.coverDomain.get (j.cast a.full_length) := by
  have h : ∀ (l : List a.D.lifted.Point) (e : a.cells.map a.fullPoint = l)
      (v : Fin a.cells.length) (t : a.cells.length = l.length),
      a.fullPoint (a.cells.get v) = l.get (v.cast t) := by
    rintro _ rfl v t
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  exact h _ a.fullCells (j.cast ((List.length_map _).symm.trans
    (congrArg List.length a.cells_eq)).symm)
    ((List.length_map _).symm.trans (congrArg List.length a.fullCells))

def ordered : Fin a.points.length ≃ a.D.lifted.Point :=
  Equiv.ofBijective (fun j => a.fullPoint (a.atIndex j)) (by
    constructor
    · intro j k e
      dsimp only at e
      rw [a.full_get,a.full_get,a.coverDistinct.get_inj_iff] at e
      have h := congrArg Fin.val e
      exact Fin.ext h
    · intro p
      obtain ⟨k,h⟩ := List.mem_iff_get.mp (a.coverFull p)
      exact ⟨k.cast a.full_length.symm,(a.full_get _).trans h⟩)

def fullAction : a.D.lifted.ambient →* Perm a.points.length :=
  a.ordered.symm.permCongrHom.toMonoidHom.comp a.D.lifted.mixedAction.toPerm

theorem full_faithful : Function.Injective a.fullAction :=
  a.ordered.symm.permCongrHom.injective.comp a.D.lifted.mixed_faithful

abbrev faithfulAction := a.fullAction.comp a.upper.subtype

theorem upper_injective : Function.Injective a.faithfulAction :=
  a.full_faithful.comp a.upper.subtype_injective

abbrev raisedTurn (g : a.D.lifted.ambient) (c : a.Cell) :=
  a.D.lifted.mixedAction.act (a.fullPoint c) g

theorem full_inverse (g : a.D.lifted.ambient) (j : Fin a.points.length) :
    a.raisedTurn g (a.atIndex j) = a.ordered ((a.fullAction g)⁻¹ j) := by
  rw [← map_inv]
  change _ = a.ordered (a.ordered.symm (a.D.lifted.mixedAction.toPerm g⁻¹ (a.ordered j)))
  rw [Equiv.apply_symm_apply,map_inv,RightAction.inv_toPerm_apply]
  rfl

theorem full_test (g : a.D.lifted.ambient) (j k : Fin a.points.length) :
    a.raisedTurn g (a.atIndex j) = a.fullPoint (a.atIndex k) ↔
      k.val = ((a.fullAction g)⁻¹ j).val := by
  rw [a.full_inverse]
  change a.ordered _ = a.ordered k ↔ _
  rw [a.ordered.injective.eq_iff,Fin.val_inj,eq_comm]

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
