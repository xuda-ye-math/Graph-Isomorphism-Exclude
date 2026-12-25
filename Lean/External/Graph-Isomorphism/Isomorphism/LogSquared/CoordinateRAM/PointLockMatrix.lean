module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockDual

@[expose] public section

/-! # Use one forward matrix for the primal and dual stabilizer predicates -/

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
open GI.Position.Equalizer GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Affine.Chart GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead

namespace Letters
variable {T : Type} [Group T] {w : ℕ} (C : LinearChart T w)

def fixes (transpose : Bool) (g : C.G) (v : C.I → C.F) :=
  ∀ k, (∑ j, (if transpose then (C.matrix g).val j k else (C.matrix g).val k j) * v j) = v k

end Letters

variable (a : PointBoard) (k : Heavy a.A a.w a.u)
abbrev localChart := a.D.chart (a.A.color k.val)
abbrev localElement (g : Main a.D) := g.val.val.base k.val (a.A.color k.val)

theorem forward (g : Main a.D) :
    ((globalHeavy a.D).action k).act g⁻¹ =
      ((a.localChart k).matrix (a.localElement k g)).val.mulVecLin := by
  let z := arrow a.D (Main a.D).subtype (main_names a.D) k
  change ((linear a.D (a.A.color k.val)) ((z g⁻¹)⁻¹ (a.A.color k.val))).toLinearMap = _
  rw [map_inv,inv_inv]
  rfl

theorem fixedVector (g : Main a.D) (v : (globalHeavy a.D).V k) :
    g ∈ (globalHeavy a.D).atVector ⟨k,v⟩ ↔
      Letters.fixes (a.localChart k) false (a.localElement k g) v := by
  rw [← Subgroup.inv_mem_iff]
  change ((globalHeavy a.D).action k).act g⁻¹ v = v ↔ _
  rw [a.forward k g]
  exact ⟨fun e i => congrFun e i, fun h => funext h⟩

theorem fixedForm (g : Main a.D) (v : (globalHeavy a.D).V k) :
    g ∈ (globalHeavy a.D).atForm ⟨k,dual a.D (Main a.D).subtype (main_names a.D) k v⟩ ↔
      Letters.fixes (a.localChart k) true (a.localElement k g) v := by
  let y := dual a.D (Main a.D).subtype (main_names a.D) k v
  change (((globalHeavy a.D).action k).act g⁻¹).dualMap y = y ↔ _
  rw [a.forward k g]
  exact Letters.dualTest _ v

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
