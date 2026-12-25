module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockBase

@[expose] public section

/-! # Index the actual lift in the local chart, before projection by the scalar kernel -/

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

variable (a : PointBoard)

theorem entryRank (c : a.Cell) :
    Roster.rank (a.D.chart (a.shade c.1)).elements (a.entry c (a.shade c.1)) = c.2.val := by
  let v := a.shade c.1
  let l := (a.D.chart v).elements
  let j : Fin l.rows.length := c.2.cast ((a.coverLength c.1).trans (List.length_map _))
  have hh : a.liftRow c = a.D.encode v (l.rows.get j) := by
    change (l.rows.map (a.D.encode v)).get (j.cast (List.length_map _).symm) = _
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  have e : a.entry c v = l.rows.get j := by
    unfold entry
    rw [hh]
    exact GI.Vector.Coordinates.LocalProduct.extract a.D.groups v _
  exact (congrArg (Roster.rank l) e).trans (Roster.rank_at l j)

theorem baseRank (g : Main a.D) (k : Heavy a.A a.w a.u) :
    Roster.rank (a.D.chart (a.A.color k.val)).elements
      (g.val.val.base k.val (a.A.color k.val)) = (a.baseCell g.val k.val).2.val := by
  obtain ⟨p,q⟩ := a.baseEffect g.val k.val
  have e : a.A.color k.val = a.shade (a.baseCell g.val k.val).1 := by
    apply congrArg a.A.color
    exact (Equiv.Perm.inv_eq_iff_eq.mpr (main_names a.D g k).symm).symm.trans p
  rw [q,e]
  exact a.entryRank _

theorem CoverTests.baseRankRead (h : CoverTests Γ x) (g : ∀ i, Main (x i).D)
    (hg : Scan.Table Γ (fun i => (x i).fullAction (g i).val))
    (k : ∀ i, Heavy (x i).A (x i).w (x i).u)
    (hk : Num Γ (fun i => ((x i).numberAt (k i).val).val)) :
    Num Γ (fun i => Roster.rank ((x i).D.chart ((x i).A.color (k i).val)).elements
      ((g i).val.val.base (k i).val ((x i).A.color (k i).val))) :=
  (h.baseRead (fun i => (g i).val) hg (fun i => (k i).val) hk).row.congr
    fun i => ((x i).baseRank (g i) (k i)).symm

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
