module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutFiber

@[expose] public section

/-! # Express the full kernel test with numbered masks, cardinalities and fixed points -/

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

open GI.Position.Equalizer GI.Position.Batches GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.First.Quartic.LabelScheme GI.RAM.QuarticProjection
open GI.RAM.First.Affine.Chart
attribute [local instance] pointType ambientEq
namespace CutRow
variable {b : α → CutRow}

section
variable (v : CutRow) (g : v.stab)

theorem fixed_iff (k : v.a.Place) :
    (v.turnAt g k).val = k.val ↔ (v.inclusion g).val.outer (v.atPlace k) = v.atPlace k := by
  refine Fin.val_inj.trans ?_
  have t := Ordered.outer_apply v.a.D.lifted.action v.a.places (v.inclusion g) k
  refine (Ordered.slot v.a.places).injective.eq_iff.symm.trans ?_
  exact iff_of_eq (congrArg (fun z => z = v.atPlace k) t)

def testPlace (k : v.a.Place) := v.letter k →
  Equiv.Perm.sign (v.masked k g) = 1 ∧
  (v.atPlace k ∉ v.field → (v.rest k).card < 5 → (v.turnAt g k).val = k.val)

theorem test_iff :
    g ∈ v.H ↔ ∀ k, v.testPlace g k := by
  rw [H,χ,watch,CutTest.criterion]
  have eq (k : v.a.Place) : v.testPlace g k ↔
      (v.a.D.lifted.letter (v.label k) →
        Equiv.Perm.sign (CutTest.piece v.a.D.lifted v.field v.inclusion
          (GI.LogSquared.Positions.Mixed.Chart.stable v.a.D
            (namedMap v.a.D v.a.upper.subtype) v.k) g (v.atPlace k)) = 1 ∧
        (v.atPlace k ∉ v.field → (v.a.D.lifted.fiber (v.label k) \ v.field).card < 5 →
          (v.inclusion g).val.outer (v.atPlace k) = v.atPlace k)) := by
    exact imp_congr_right fun _ =>
      and_congr (iff_of_eq (congrArg (fun u => u = 1)
        (Equiv.Perm.sign_permCongr (Ordered.number v.a.places)
          (CutTest.piece v.a.D.lifted v.field v.inclusion
            (GI.LogSquared.Positions.Mixed.Chart.stable v.a.D
              (namedMap v.a.D v.a.upper.subtype) v.k) g (v.atPlace k)))))
        (imp_congr_right fun _ => imp_congr
          (iff_of_eq (congrArg (fun n => n < 5) (v.rest_card k))) (v.fixed_iff g k))
  constructor
  · exact fun h k => (eq k).mpr (h (v.atPlace k))
  intro h x
  obtain ⟨k,rfl⟩ := (Ordered.number v.a.places).symm.surjective x
  exact (eq k).mp (h k)

end

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
