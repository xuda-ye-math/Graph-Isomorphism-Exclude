module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairSource
public import Isomorphism.LogSquared.CoordinateRAM.PointLockCodes
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreOrthogonal

@[expose] public section

/-! # Read evaluation at a common site as a zero dot product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Coordinates
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.Position.Equalizer GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.ShortRead PrefixRead RowPoints

theorem zero_ranked {T : Type} [Group T] {w : ℕ} (L : LinearChart T w)
    (v u : L.I → L.F) :
    chartPair L (Roster.rank L.vectors v) (Roster.rank L.vectors u) ↔
      dotProduct v u = 0 := by
  unfold chartPair ModelPlay.zeroAt
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    have e : i = Roster.position L.vectors v := Fin.ext hi
    have f : j = Roster.position L.vectors u := Fin.ext hj
    rw [e,f,Roster.retrieve,Roster.retrieve] at h
    exact h
  · intro h
    refine ⟨Roster.position L.vectors v,rfl,Roster.position L.vectors u,rfl,?_⟩
    rw [Roster.retrieve,Roster.retrieve]
    exact h

theorem commonPair (a : PointBoard) (k : Heavy a.A a.w a.u)
    (v : (globalHeavy a.D).V k) (f : (globalHeavy a.D).covectors k) :
    chartPair (a.localChart k) (Roster.rank (a.vecAt k) v) (Roster.rank (a.formAt k) f) ↔
      (globalHeavy a.D).orthogonal ⟨k,v⟩ ⟨k,f⟩ := by
  rw [a.dualCode,(globalHeavy a.D).same_site]
  let u := (a.dualName k).symm f
  change chartPair (a.localChart k) (Roster.rank (a.localChart k).vectors v)
    (Roster.rank (a.localChart k).vectors u) ↔ f v = 0
  refine (zero_ranked (a.localChart k) v u).trans ?_
  have h : a.dualName k u = f := (a.dualName k).apply_symm_apply _
  rw [← h]
  exact iff_of_eq (congrArg (· = 0) (Letters.value (F := (a.localChart k).F) (I := (a.localChart k).I) u v).symm)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
