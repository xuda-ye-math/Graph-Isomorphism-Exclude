module

public import Isomorphism.LogSquared.CoordinateRAM.PointProbes

@[expose] public section

/-! # Separate motion of a position from multiplication at that position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

variable (a : PointBoard)

abbrev axis (j : a.Site) := a.positions.get j
abbrev value (c : a.Cell) := ((a.locals (a.axis c.1)).get c.2).val

def follows (g : a.A.ambient) (j k : a.Site) : Prop :=
  g.val.outer⁻¹ (a.axis j) = a.axis k

def multiplies (g : a.A.ambient) (c d : a.Cell) : Prop :=
  a.value c * g.val.base (a.axis c.1) = a.value d

theorem sameColor (g : a.A.ambient) {j k : a.Site} (h : a.follows g j k) :
    a.A.color (a.axis j) = a.A.color (a.axis k) := by
  have e := a.A.color_eq g (a.axis k)
  have f : g.val.outer (a.axis k) = a.axis j := by
    rw [← show g.val.outer⁻¹ (a.axis j) = a.axis k from h,
      Equiv.Perm.inv_def,Equiv.apply_symm_apply]
  rw [f] at e
  exact e

theorem check (g : a.A.ambient) (c d : a.Cell) :
    a.turn g (a.point c) = a.point d ↔ a.follows g c.1 d.1 ∧ a.multiplies g c d :=
  a.relates _ _ _

theorem guarded {P Q : α → Prop} (hp : Num Γ (fun i => bit (P i)))
    (hq : Num (Γ.reindex (@Subtype.val α P)) (fun i => bit (Q i.val))) :
    Num Γ (fun i => bit (P i ∧ Q i)) := by
  apply cases_word hp
  · apply Word.congr hq
    intro i
    dsimp only
    rw [and_iff_right i.property]
  · apply Word.congr (Num.const _ 0)
    intro i
    dsimp only
    rw [bit_false (show ¬(P i.val ∧ Q i.val) from fun h => i.property h.1)]

variable {β : Type} {Δ : Formula.Context β} {e : β → α}

theorem Located.pull {c : ∀ i, (x i).Cell} (h : Located Γ x c)
    (inc : Inclusion Γ Δ e) : Located Δ (fun i => x (e i)) (fun i => c (e i)) :=
  ⟨h.site.weaken inc,h.row.weaken inc⟩

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
