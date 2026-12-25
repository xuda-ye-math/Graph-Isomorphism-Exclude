module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightCompress

@[expose] public section

/-! # The projected action and the compressed light presentation -/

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

open GI.LogSquared.Positions.Mixed
attribute [local instance] upper_finite
section
variable (v : CutRow) [Fintype v.a.I]
    (h : LinearLayout v.a.A v.a.w v.a.u v.r v.a.p)

abbrev keptData := lightData v.a.D h v.a.s v.a.embedFixed v.k v.s v.generated

abbrev keptAct :=
  v.a.fullAction.comp (v.a.D.lifted.included v.field)

omit [Fintype v.a.I] in
theorem kept_injective : Function.Injective v.keptAct :=
  v.a.full_faithful.comp (v.a.D.lifted.included_inj v.field)

omit [Fintype v.a.I] in
theorem light_injective : Function.Injective v.lightAct :=
  v.a.full_faithful.comp ((side v.a.D v.k).subtype_injective.comp
    (remainder v.a.D v.a.embedFixed v.k).subtype_injective)

omit [Fintype v.a.I] in
theorem compatible :
    v.keptAct.comp (GI.LogSquared.Positions.Mixed.Chart.inclusion v.a.D v.a.embedFixed v.k) = v.lightAct := by
  apply MonoidHom.ext
  intro g
  let E := v.a.D.lifted.retainedEquiv v.field
  exact congrArg (fun y => v.a.fullAction ((side v.a.D v.k).subtype y))
    (E.symm_apply_apply g.val)

theorem actual_short :
    compressGenerators (v.projectedRows.map v.lightAct) =
      (v.keptData h).compress.actual.map v.lightAct :=
  actual_compression (v.keptData h) v.lightAct v.light_injective

end

theorem ScanCut.compressedActual (s : ScanCut Γ b)
    [∀ i, Fintype (b i).a.I]
    (h : ∀ i, LinearLayout (b i).a.A (b i).a.w (b i).a.u (b i).r (b i).a.p) :
    PermList Γ (fun i => ((b i).keptData (h i)).compress.actual.map (b i).lightAct) :=
  (s.lightGenerators.compressed s.names.total).congr fun i =>
    congrArg (Codec.permutation _).list.put ((b i).actual_short (h i))

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
