module

public import Isomorphism.LogSquared.CoordinateRAM.PolarPairs

@[expose] public section

/-! # Retain exactly the nonzero pairs in the selected finite field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace PolarPlay

open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Orthogonal QuadraticMap Module

def parameters (B : Format) :=
  (B.table.rows.product B.table.rows).filter (fun a => decide (a ≠ 0))

variable {B : α → Format}

theorem parameterLists (h : Supply Γ B) :
    Archive.Visible Γ (fun i (x : (B i).K × (B i).K) => (B i).pack x.1)
      (fun i => parameters (B i)) ∧
    Archive.Visible Γ (fun i (x : (B i).K × (B i).K) => (B i).pack x.2)
      (fun i => parameters (B i)) := by
  obtain ⟨u,v⟩ := pairViews h.table
  let l := fun i => (B i).table.rows.product (B i).table.rows
  let n := fun i => (l i).length
  let q := fun i (a : (B i).K × (B i).K) => decide (a ≠ 0)
  have hx : Scalar (Γ.bindFin n) (fun z => B z.1) (fun z => ((l z.1).get z.2).1) := u.entries
  have hy : Scalar (Γ.bindFin n) (fun z => B z.1) (fun z => ((l z.1).get z.2).2) := v.entries
  have w := h.lift n
  have test : Num (Γ.bindFin n) (fun z => bit (q z.1 ((l z.1).get z.2) = true)) := by
    apply (bit_not (bit_and (hx.eq w.null w) (hy.eq w.null w))).congr
    intro z
    simp only [q,decide_eq_true_eq,ne_eq,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  exact ⟨u.filter q test,v.filter q test⟩

end PolarPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
