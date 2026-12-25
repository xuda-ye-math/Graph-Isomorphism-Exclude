module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockCell

@[expose] public section

/-! # Recover the base component by moving the identity of its local group -/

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
abbrev siteOf (k : a.X) := a.siteAt (a.numberAt k)

theorem axis_siteOf (k : a.X) : a.axis (a.siteOf k) = k :=
  (Ordered.number a.places).symm_apply_apply k

def baseCell (g : a.D.lifted.ambient) (k : a.X) :=
  a.atIndex ((a.fullAction g)⁻¹ (a.cellIndex (a.unitCell (a.siteOf k))))

theorem baseEffect (g : a.D.lifted.ambient) (k : a.X) :
    g.val.outer⁻¹ k = a.axis (a.baseCell g k).1 ∧ g.val.base k = a.entry (a.baseCell g k) := by
  let c := a.unitCell (a.siteOf k)
  have e : a.raisedTurn g c = a.fullPoint (a.baseCell g k) := by
    have p := a.full_inverse g (a.cellIndex c)
    rw [a.cell_spec] at p
    exact p
  have z := (a.lifted_test g c (a.baseCell g k)).mp e
  rw [show a.axis c.1 = k from a.axis_siteOf k,show a.entry c = 1 from a.unit_entry _,
    one_mul] at z
  exact z

theorem CoverTests.baseRead (h : CoverTests Γ x) (g : ∀ i, (x i).D.lifted.ambient)
    (hg : Scan.Table Γ (fun i => (x i).fullAction (g i)))
    (k : ∀ i, (x i).X) (hk : Num Γ (fun i => ((x i).numberAt (k i)).val)) :
    Located Γ x (fun i => (x i).baseCell (g i) (k i)) := by
  let c := fun i => (x i).unitCell ((x i).siteOf (k i))
  have p := h.toLengths.indexCell c (h.unit (fun i => (x i).siteOf (k i)) hk)
  exact h.toLengths.locate _ ((hg.inv h.total).apply (j := fun i => (x i).cellIndex (c i)) p)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
