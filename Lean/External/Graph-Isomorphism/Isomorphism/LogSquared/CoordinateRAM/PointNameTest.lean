module

public import Isomorphism.LogSquared.CoordinateRAM.PointFullAction
public import Isomorphism.LogSquared.CoordinateRAM.PointProbes
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-! # A lifted permutation fixes the heavy names exactly when it preserves their position indices -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.RAM.First.Quartic.LabelScheme
variable (a : PointBoard)

abbrev positionOf (j : Fin a.points.length) : a.Site := (a.atIndex j).1

abbrev isHeavy (k : a.Site) : Prop :=
  Nat.clog 2 (a.u+2) ≤ a.w (a.A.color (a.positions.get k))

theorem front (j : Fin a.points.length) :
    (a.ordered j).val.1 = a.positions.get (a.positionOf j) := rfl

theorem fronts (x : a.X) : ∃ j, a.positions.get (a.positionOf j) = x := by
  obtain ⟨j,hj⟩ := a.ordered.surjective (a.D.lifted.identityPoint x)
  exact ⟨j,(a.front j).symm.trans (congrArg (fun v : a.D.lifted.Point => v.val.1) hj)⟩

theorem moved (g : a.upper) (j : Fin a.points.length) :
    a.positions.get (a.positionOf ((a.faithfulAction g)⁻¹ j)) =
      g.val.val.outer⁻¹ (a.positions.get (a.positionOf j)) := by
  exact congrArg (fun v : a.D.lifted.Point => v.val.1) (a.full_inverse g.val j).symm

def fixedPositions (g : a.upper) : Prop :=
  ∀ j : Fin a.points.length, a.isHeavy (a.positionOf j) →
    (a.positionOf ((a.faithfulAction g)⁻¹ j)).val = (a.positionOf j).val

theorem fixes_iff (g : a.upper) :
    a.fixedPositions g ↔ ∀ i : Heavy a.A a.w a.u, g.val.val.outer i.val = i.val := by
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := a.fronts i.val
    have ht : a.isHeavy (a.positionOf j) := by
      unfold isHeavy
      rw [hj]
      exact i.property
    have e := a.moved g j
    rw [Fin.ext (h j ht),hj] at e
    exact (Equiv.Perm.inv_eq_iff_eq.mp e.symm).symm
  · intro h j hj
    apply congrArg Fin.val
    apply a.D.positionOrder.distinct.get_inj_iff.mp
    rw [a.moved]
    exact Equiv.Perm.inv_eq_iff_eq.mpr (h ⟨_,hj⟩).symm

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
