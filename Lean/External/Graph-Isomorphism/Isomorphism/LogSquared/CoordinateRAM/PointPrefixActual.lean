module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRank

@[expose] public section

/-! # The deck of a successful span uses the actual product and the two given alphabets -/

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
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq

open GI.RAM.ShortRead
namespace BranchPlan

open GI.LogSquared.Positions.Mixed
namespace Reached

variable {a : PointBoard} [Fintype a.I] {r : ℕ} {d : a.BranchPlan r}
    {l : Reached d} {u : Stored d} (b : l.Hit u)

open PrefixRead GI.LogSquared.Models

namespace Hit

abbrev sites (a : PointBoard) [Fintype a.I] : CoverTable (Heavy a.A a.w a.u) where
  rows := heavyOrder a.D
  all := suborder_full a.D _
  unique := suborder_distinct a.D _

def deck : Deck where
  G := l.Eligible u
  K := remainder a.D a.embedFixed l.k
  I := Heavy a.A a.w a.u
  A := atBatch a.D (space u) u.left l.k
  eqFrame := frameEq a.D
  D := b.rows
  N := 4*r
  n := a.points.length
  U := l.pairs u
  F := onProduct a.D a.embedFixed (space u) u.left l.k d.layout a.s
  frame := Roster.stamp (frameVectors a.D (Main a.D).subtype (main_names a.D))
    (frameForms a.D (Main a.D).subtype (main_names a.D))
  site := fun j => Codec.nat.put (Roster.rank (sites a) j)

theorem requested (m : (globalHeavy a.D).Frame) (i : Option (Heavy a.A a.w a.u))
    (w : l.Eligible u) (hm : (globalHeavy a.D).length m ≤ 4*r) (hw : w ∈ b.rows.reps m i) :
    ((m,i),w) ∈ b.tickets := by
  unfold tickets queries
  apply List.mem_flatMap.mpr
  refine ⟨(m,i),(marks_iff a.D r m i).mpr hm,?_⟩
  dsimp only [rows,GI.LogSquared.Positions.Mixed.Chart.data] at hw
  exact List.mem_map.mpr ⟨w,hw,rfl⟩

theorem actual (m : (globalHeavy a.D).Frame) (i : Option (Heavy a.A a.w a.u))
    (w : l.Eligible u) (hm : (globalHeavy a.D).length m ≤ 4*r) (hw : w ∈ b.rows.reps m i) :
    b.rows.reply m i w = b.light ((m,i),w) :=
  b.recorded_eq _ (b.requested m i w hm hw)

end Hit
end Reached
end BranchPlan

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
