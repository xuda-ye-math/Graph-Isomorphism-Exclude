module

public import Isomorphism.LogSquared.CoordinateRAM.PointLockTest

@[expose] public section

/-! # Read the index of a specified cell in the faithful permutation domain -/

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
def cellIndex (c : a.Cell) : Fin a.points.length := (a.atIndex_onto c).choose

theorem cell_spec (c : a.Cell) : a.atIndex (a.cellIndex c) = c :=
  (a.atIndex_onto c).choose_spec

theorem cell_iff (c : a.Cell) (j : Fin a.points.length) :
    (a.atIndex j).1.val = c.1.val ∧ (a.atIndex j).2.val = c.2.val ↔
      j.val = (a.cellIndex c).val := by
  rw [← Fin.ext_iff (a := j)]
  constructor
  · rintro ⟨h,k⟩
    apply a.ordered.injective
    change a.fullPoint (a.atIndex j) = a.fullPoint (a.atIndex (a.cellIndex c))
    rw [a.cell_spec]
    apply congrArg a.fullPoint
    have he {m n : ℕ} {u : Fin m} {v : Fin n} (e : m = n) (w : u.val = v.val) :
        HEq u v := by
      subst n
      exact heq_of_eq (Fin.ext w)
    have e : (a.atIndex j).1 = c.1 := Fin.ext h
    exact Sigma.ext e (he (congrArg a.span e) k)
  · rintro rfl
    rw [a.cell_spec]
    exact ⟨rfl,rfl⟩

theorem Lengths.indexCell (h : Lengths Γ x) (c : ∀ i, (x i).Cell) (hc : Located Γ x c) :
    Num Γ (fun i => ((x i).cellIndex (c i)).val) := by
  let n := fun i => (x i).points.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have t := (h.pull inc).locate Sigma.snd (Num.finIndex Γ n)
  apply Solvable.uniqueValue h.total (fun i => ((x i).cellIndex (c i)).isLt)
  exact (bit_and (bit_eq_num t.site (hc.site.liftFin n))
    (bit_eq_num t.row (hc.row.liftFin n))).congr fun z =>
      congrArg bit (propext ((x z.1).cell_iff (c z.1) z.2))

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
