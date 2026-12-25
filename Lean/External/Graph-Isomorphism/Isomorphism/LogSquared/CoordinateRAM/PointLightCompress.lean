module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightGenerators

@[expose] public section

/-! # Compression of both generator lists in any faithful numbering -/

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
variable {G X L P ι : Type} [Group G] [Fintype X] [DecidableEq X]
    [DecidableEq ι] [Group L] {A : Layout G X ι} {η : L →* A.ambient} {t n : ℕ}
    (R : Presentation A η P t) [DecidableEq G] [Fintype P] [DecidableEq P]

theorem actual_compression (u : L →* Perm n) (hu : Function.Injective u) :
    compressGenerators (R.actual.map u) = R.compress.actual.map u := by
  let _ := A.ambientEq
  let _ := R.actualEq
  let d := R.domain.restrict η R.injective
  exact Window.compress_map u hu (Sift.fastMember_correct d.action d.injective
    d.points d.complete) groupMember_spec R.actual

theorem ambient_compression (u : A.ambient →* Perm n) (hu : Function.Injective u) :
    compressGenerators (R.ambient.map u) = R.compress.ambient.map u := by
  let _ := A.ambientEq
  exact Window.compress_map u hu (Sift.fastMember_correct R.domain.action R.domain.injective
    R.domain.points R.domain.complete) groupMember_spec R.ambient
end

end CutRow
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
