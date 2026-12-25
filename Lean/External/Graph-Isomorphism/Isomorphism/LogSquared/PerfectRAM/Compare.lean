module

public import Isomorphism.LogSquared.PerfectRAM.Marker
public import Isomorphism.LogSquared.PerfectRAM.Fixer

@[expose] public section

/-! # Equality of marked conjugates by one lower-subgroup test -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.LogSquared.Affine.Marker (localAction)
open GI.LogSquared.Affine (Marker)
namespace Source
variable (u : Source) (j : u.w.Row)

theorem compare (z : Marker u.w (u.label j)) (t : u.lift j)
    (ht : u.projection j t = z.element) (g f : u.fixer j) :
    u.act (u.conjugate j g⁻¹ t).val *
      (u.act (u.conjugate j f⁻¹ t).val)⁻¹ ∈ listGroup (u.w.lower.gens.map (u.act)) ↔
      (localAction u.w (u.label j)).act z.element g =
        (localAction u.w (u.label j)).act z.element f := by
  rw [Affine.Seed.Regular.same u.w (u.label j) _ u.view.faithful]
  change 1 * u.projection j (u.conjugate j g⁻¹ t) =
    1 * u.projection j (u.conjugate j f⁻¹ t) ↔ _
  rw [one_mul,one_mul,u.projects,u.projects,ht]
  rfl

end Source

open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))

include h
omit hj in
theorem moved_word (t : ∀ i, (u i).lift (j i))
    (ht : Scan.Table Γ (fun i => (u i).act (t i).val))
    (g : ∀ i, (u i).fixer (j i))
    (hg : Scan.Table Γ (fun i => (u i).loop (j i) (g i))) :
    Scan.Table Γ (fun i => (u i).act
      ((u i).conjugate (j i) (g i)⁻¹ (t i)).val) := by
  apply Word.congr (((hg.inv h.seed.degree).mul ht h.seed.degree).mul hg h.seed.degree)
  intro i
  simp only [Source.conjugate,Source.loop,inv_inv,Subgroup.coe_inv,map_mul,map_inv,
    MonoidHom.comp_apply,Subgroup.subtype_apply]

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
