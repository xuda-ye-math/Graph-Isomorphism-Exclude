module

public import Isomorphism.LogSquared.CoordinateRAM.PointKernelTables

@[expose] public section

/-! # The section uses the first covering row with the requested projection -/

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

variable (a : PointBoard)

theorem first_encoded (i : a.I) (b : a.A.locals i) :
    ∃ j : Fin (a.D.atColor i).length,
      ((a.D.atColor i).get j).val = (a.D.encode i (a.D.pick i b)).val ∧
      a.D.read i ((a.D.atColor i).get j).val = b.val ∧
      ∀ k : Fin (a.D.atColor i).length, k.val < j.val →
        a.D.read i ((a.D.atColor i).get k).val ≠ b.val := by
  let d := a.D.chart i
  let p := fun g : d.G => decide ((d.project g).val = b.val)
  cases e : d.elements.rows.find? p with
  | none =>
    obtain ⟨g,he⟩ := d.onto b
    have f := List.find?_eq_none.mp e g (d.elements.all g)
    simp [p,he] at f
  | some g =>
    obtain ⟨hg,j,hj,he,first⟩ := List.find?_eq_some_iff_getElem.mp e
    have pick : a.D.pick i b = g := by
      change (d.elements.rows.find? p).getD 1 = g
      rw [e]
      rfl
    have len : (a.D.atColor i).length = d.elements.rows.length := List.length_map _
    have get (k : Fin (a.D.atColor i).length) :
        (a.D.atColor i).get k = a.D.encode i (d.elements.rows.get (k.cast len)) := by
      exact RowPoints.rankedPair (a.D.atColor i) d.elements.rows id (a.D.encode i)
        (List.map_id _) k len
    let r : Fin (a.D.atColor i).length := ⟨j,len.symm ▸ hj⟩
    have er : d.elements.rows.get (r.cast len) = g := he
    refine ⟨r,?_,?_,?_⟩
    · rw [get,er,pick]
    · rw [get,er,Atlas.read_encode]
      exact of_decide_eq_true hg
    · intro k lt
      rw [get,Atlas.read_encode]
      intro h
      have ok : p (d.elements.rows.get (k.cast len)) = true := decide_eq_true h
      have bad : (!p (d.elements.rows.get (k.cast len))) = true := first k.val lt
      rw [ok] at bad
      contradiction

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
