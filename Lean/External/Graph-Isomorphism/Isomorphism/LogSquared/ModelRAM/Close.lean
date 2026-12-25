module

public import Isomorphism.LogSquared.ModelRAM.Subgroup

@[expose] public section

/-! # Installing the closure of a decidable matrix condition -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)} {x y : ∀ i, (d i).G}

theorem CoordinateTable.close (w : CoordinateTable Γ u m d r)
    (test : ∀ i, (d i).G → Bool) (P : ∀ i, (d i).G → Prop)
    (ok : ∀ i g, test i g = true ↔ P i g)
    (b : Num (Γ.bindFin fun i => (d i).n)
      (fun z => bit (test z.1 ((d z.1).rows.get z.2) = true))) :
    let H := fun i => Subgroup.closure {g | P i g}
    let v := fun i => (d i).table.close (test i) (P i) (ok i)
    CoordinateTable Γ u m (fun i => (d i).inside (H i) (v i))
      (fun i => (r i).inside (H i) (v i)) := by
  let l := fun i => (d i).rows.filter (test i)
  let H := fun i => Subgroup.closure {g | P i g}
  have e (i) : listGroup (l i) = H i := by
    unfold listGroup H
    congr 1
    ext g
    exact List.mem_filter.trans ⟨fun a => (ok i g).mp a.2,
      fun a => ⟨(d i).table.all g,(ok i g).mpr a⟩⟩
  exact w.generate H l e (w.toPerms (l := l) (w.rows.filter test b))

end GI.LogSquared.Wide.Wire.ModelPlay
end
