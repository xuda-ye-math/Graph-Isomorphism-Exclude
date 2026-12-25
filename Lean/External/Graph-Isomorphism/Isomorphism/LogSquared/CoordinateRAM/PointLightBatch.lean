module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightAmbient

@[expose] public section

/-! # Use the same numbered domain to compute the unmarked span generators -/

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

abbrev rawAct := v.a.fullAction.comp (rawBatch v.a.D v.k).subtype

theorem raw_images :
    (onSupport v.a.D h v.a.s v.k).map v.rawAct =
      (support v.a h v.field).map v.a.fullAction :=
  Prime.internal_map v.a.fullAction _ _ ((v.a.D.lifted).supported_group
    (data v.a h).domain (data v.a h).positions (data v.a h).ambient
    (data v.a h).complete (data v.a h).ambient_top v.field)

end

variable [∀ i, Fintype (b i).a.I]
    (l : ∀ i, LinearLayout (b i).a.A (b i).a.w (b i).a.u (b i).r (b i).a.p)

theorem Display.rawBatchList (s : Display Γ b)
    (t : CoverTests Γ (fun i => (b i).a))
    (g : PermList Γ (fun i => (data (b i).a (l i)).ambient.map (b i).a.fullAction)) :
    PermList Γ (fun i => (onSupport (b i).a.D (l i) (b i).a.s (b i).k).map (b i).rawAct) :=
  (supportList l t g _ s.maskField).congr fun i =>
    congrArg (Codec.permutation _).list.put ((b i).raw_images (l i)).symm

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
