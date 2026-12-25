module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightRestriction

@[expose] public section

/-! # Evaluate a projected generator on the original ordered domain -/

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

theorem Display.lightTable (h : Display Γ b) (g : ∀ i, (b i).H)
    (hg : Scan.Table Γ (fun i => (b i).u (g i).val)) :
    Scan.Table Γ (fun i => (b i).lightAct ((b i).imageMap (g i))) := by
  let n := fun i => (b i).a.points.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have j := Num.finIndex Γ n
  have w := (h.names.toLengths.pull inc).locate Sigma.snd j
  have f := (h.pull inc).fieldBit (fun z => (b z.1).origin z.2) w.site
  apply Scan.table h.names.total
  apply (f.iteEq (Num.const _ 1) j ((hg.liftFin n).apply (j := Sigma.snd) j)).congr
  intro z
  rw [restrict_point]
  simp only [bit_eq,Function.comp_apply]
  split <;> rfl

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
