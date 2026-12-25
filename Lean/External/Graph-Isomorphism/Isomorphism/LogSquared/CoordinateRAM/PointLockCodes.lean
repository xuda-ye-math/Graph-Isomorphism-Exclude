module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockMatrix

@[expose] public section

/-! # Pass from a covector code to the corresponding basis coordinates -/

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

variable (a : PointBoard) (k : Heavy a.A a.w a.u)
abbrev dualName := dual a.D (Main a.D).subtype (main_names a.D) k

theorem dualRank (v : (globalHeavy a.D).V k) :
    Roster.rank (a.formAt k) (a.dualName k v) = Roster.rank (a.vecAt k) v := by
  let l := a.vecAt k
  let m := a.formAt k
  let j := Roster.position l v
  let p : Fin m.rows.length := j.cast (List.length_map _).symm
  have h : m.rows.get p = a.dualName k v := by
    change (l.rows.map (a.dualName k)).get (j.cast (List.length_map _).symm) = _
    have e : (l.rows.map (a.dualName k)).get (j.cast (List.length_map _).symm) =
        a.dualName k (l.rows.get j) := by
      simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
    rw [e,show l.rows.get j = v from Roster.retrieve l v]
  exact (congrArg (Roster.rank m) h.symm).trans (Roster.rank_at m p)

theorem dualCode (v : (globalHeavy a.D).covectors k) :
    Roster.rank (a.formAt k) v =
      Roster.rank (a.localChart k).vectors ((a.dualName k).symm v) := by
  have e := a.dualRank k ((a.dualName k).symm v)
  rw [Equiv.apply_symm_apply] at e
  exact e

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
