module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightJobs

@[expose] public section

/-! # A pure site permutation preserves every local element rank -/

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

open GI.Position.Equalizer
namespace RosterRead

variable (a : PointBoard)

theorem axis_rank (j : a.Site) : (a.numberAt (a.axis j)).val = j.val := by
  let k := j.cast (Ordered.length a.places)
  exact congrArg Fin.val ((Ordered.number a.places).apply_symm_apply k)

private theorem list_inj {X : Type} {s t : List X} (hs : s.Nodup) (e : s = t)
    (j : Fin s.length) (k : Fin t.length) :
    s.get j = t.get k ↔ j.val = k.val := by
  subst t
  rw [hs.get_inj_iff,Fin.ext_iff]

theorem copies (c d : a.Cell) (e : a.shade c.1 = a.shade d.1) :
    a.entry c = a.entry d ↔ c.2.val = d.2.val := by
  let l := fun j : a.Site => (a.coverAt (a.axis j)).map Subtype.val
  have hn : (l c.1).Nodup :=
    (CutRow.distinct_at a _).map Subtype.val_injective
  have eq : l c.1 = l d.1 := congrArg (fun i => (a.D.atColor i).map Subtype.val) e
  let j := c.2.cast ((a.coverLength c.1).trans (List.length_map Subtype.val).symm)
  let k := d.2.cast ((a.coverLength d.1).trans (List.length_map Subtype.val).symm)
  have q := list_inj hn eq j k
  simpa only [l,j,k,List.get_eq_getElem,List.getElem_map,Fin.val_cast,entry,liftRow] using q

theorem pure_test (g : a.D.lifted.ambient) (hg : ∀ j, g.val.base j = 1) (c d : a.Cell) :
    a.raisedTurn g c = a.fullPoint d ↔
      (a.numberAt (g.val.outer (a.axis d.1))).val = c.1.val ∧ c.2.val = d.2.val := by
  rw [a.lifted_test,hg,mul_one,Equiv.Perm.inv_eq_iff_eq,eq_comm (a := a.axis c.1),
    ← axis_rank a c.1,Fin.val_inj,(Ordered.number a.places).injective.eq_iff]
  refine and_congr_right fun e => copies a c d ?_
  exact (congrArg a.A.color e.symm).trans (a.D.lifted.color_eq g _)

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
