module

public import Isomorphism.LogSquared.PerfectRAM.Size

@[expose] public section

/-! # The small image roster in the canonical quotient order -/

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


open GI.LogSquared.Affine (table)
namespace Source
variable (u : Source) (j : u.w.Row)

theorem image_roster :
    letI := u.w.imageEq (u.label j)
    GI.Service.elements (u.images j) (u.w.order (u.label j)) = table u.w (u.label j) := by
  let := u.w.imageEq (u.label j)
  unfold table
  rw [← List.ofFn_eq_map]
  exact GI.RAM.First.Affine.Chart.Number.elements_order (u.images j)
    (u.w.order (u.label j)) (u.w.imageGenerators_eq _) (u.w.exact_order _).symm

theorem bound : Nat.card (listGroup (u.images j)) ≤ u.w.order (u.label j) := by
  rw [images,u.w.imageGenerators_eq,Subgroup.card_top,u.w.exact_order]

end Source

open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
variable (hp : Num Γ (fun i => (Scales.mk (u i).d).P))
    (hs : ∀ i, (u i).w.order ((u i).label (j i)) ≤
      Seed.cap (u i).d GI.LogSquared.Chief.tablePower)

include h hj hp hs

theorem image_roster : Shown Γ (fun i => (u i).display (j i))
    (fun i => table (u i).w ((u i).label (j i))) := by
  have data := h.display j hj
  have known := Atom.Probe.Regular.elements (fun i => (u i).display (j i))
    (fun i => (u i).images (j i)) _ data.1 data.2 (h.image_order j hj hp hs)
    (fun i => (u i).bound (j i))
  apply Word.congr known
  intro i
  exact congrArg (fun t => (Codec.permutation _).list.put
    (t.map ((u i).display (j i)).act)) ((u i).image_roster (j i))

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
