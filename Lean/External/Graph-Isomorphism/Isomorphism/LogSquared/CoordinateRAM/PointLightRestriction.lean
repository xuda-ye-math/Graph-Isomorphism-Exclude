module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightLifts

@[expose] public section

/-! # Restrict the forward permutation by fixing the removed fibers -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

namespace CutRow
variable {b : α → CutRow}


open GI.Position.Equalizer GI.Position.WreathAction

variable (v : CutRow)
abbrev origin (j : Fin v.a.points.length) : v.a.Place :=
  (v.a.atIndex j).1.cast (Ordered.length v.a.places)

theorem idle_point (g : v.a.D.lifted.ambient) (j : Fin v.a.points.length)
    (h : v.a.idleAt g (v.atPlace (v.origin j))) : v.a.fullAction g j = j := by
  have t : v.a.idleAt g (v.a.axis (v.a.atIndex j).1) := h
  apply Eq.symm
  apply Equiv.Perm.inv_eq_iff_eq.mp
  apply v.a.ordered.injective
  rw [← v.a.full_inverse]
  apply (v.a.lifted_test g (v.a.atIndex j) (v.a.atIndex j)).mpr
  exact ⟨Equiv.Perm.inv_eq_iff_eq.mpr t.1.symm,by rw [t.2,mul_one]⟩

abbrev lightAct := v.a.fullAction.comp (remainingMap v.a.D v.a.embedFixed v.k)

theorem restrict_point (g : v.H) (j : Fin v.a.points.length) :
    v.lightAct (v.imageMap g) j =
      if v.atPlace (v.origin j) ∈ v.field then j else v.u g.val j := by
  let A := v.a.D.lifted
  let p := onBatch v.a.D v.a.embedFixed v.k
  let hp := GI.LogSquared.Positions.Mixed.Chart.stable v.a.D v.a.embedFixed v.k
  let m := A.part v.field p hp g
  let z := A.remaining v.field p hp g
  change v.a.fullAction z.val j = _
  split
  · rename_i he
    exact v.idle_point z.val j ((lock_iff _).mp
      (A.complement_le v.field z.property) _ he)
  rename_i he
  have hm := v.idle_point m.val j ((within_iff _ _ _).mp m.property _ he)
  change _ = v.a.fullAction (p g.val) j
  rw [← A.factorization v.field p hp g,map_mul,Equiv.Perm.mul_apply]
  exact congrArg (v.a.fullAction z.val) hm.symm

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
