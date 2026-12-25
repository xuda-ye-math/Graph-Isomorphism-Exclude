module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightSupported

@[expose] public section

/-! # Compute the retained ambient group and the batch from one pointwise scan -/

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

section
variable (v : CutRow) [Fintype v.a.I]
    (h : LinearLayout v.a.A v.a.w v.a.u v.r v.a.p)

theorem retained_images :
    (v.keptData h).ambient.map v.keptAct =
      (support v.a h (v.a.D.lifted.kept v.field)).map v.a.fullAction := by
  change ((data v.a h).retainedGenerators v.field).map v.keptAct = _
  rw [Presentation.retainedGenerators,List.map_map]
  let Y := v.a.D.lifted.complement v.field
  have e : ⇑v.keptAct ∘ ⇑(v.a.D.lifted.retainedEquiv v.field).toMonoidHom =
      ⇑(v.a.fullAction.comp Y.subtype) := by
    funext g
    exact congrArg (fun z : Y => v.a.fullAction z.val)
      ((v.a.D.lifted.retainedEquiv v.field).symm_apply_apply g)
  rw [e]
  exact Prime.internal_map v.a.fullAction _ _ _

end

variable [∀ i, Fintype (b i).a.I]
    (l : ∀ i, LinearLayout (b i).a.A (b i).a.w (b i).a.u (b i).r (b i).a.p)

theorem Display.compressedAmbient (s : Display Γ b)
    (c : Colors Γ (fun i => (b i).a)) (t : CoverTests Γ (fun i => (b i).a))
    (g : PermList Γ (fun i => (data (b i).a (l i)).ambient.map (b i).a.fullAction)) :
    PermList Γ (fun i => ((b i).keptData (l i)).compress.ambient.map (b i).keptAct) := by
  have w := supportList l t g _ (s.maskKept c)
  apply Word.congr (w.compressed s.names.total)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact (congrArg compressGenerators ((b i).retained_images (l i)).symm).trans
    (ambient_compression ((b i).keptData (l i)) (b i).keptAct (b i).kept_injective)

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
