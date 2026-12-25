module

public import Isomorphism.LogSquared.DisplacementRAM.Walk

@[expose] public section

/-! # The displacement is independent of the chosen lift -/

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


open GI.LogSquared.Affine (Marker select)
open GI.RAM.First.Affine.Chart.Seed (stages)
open GI.Vector.Affine.Job (Seed)

attribute [local instance] Source.eqB
namespace Source
variable (u : Source) (main : GI.CFSG) (a : (u.orbit main).Index)

theorem tag_eq (t : u.N.G) (ht : u.w.q t = (u.tag main).element.val) :
    u.w.q (u.conjugated t ((u.tag main).rep a)) = u.w.q ((u.rows main).tag a) := by
  rw [u.image_of main t ht]
  exact (OrbitRows.row (u.orbit main) (u.walk main) (u.tag main).element.val
    rfl a).symm.trans ((u.tag main).value a).symm

end Source

namespace Data

variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h

variable (a : ∀ i, ((u i).orbit main).Index) (ha : Num Γ (fun i => (a i).val))
include ha

theorem rep : Scan.Table Γ (fun i => (u i).act (((u i).tag main).rep (a i))) :=
  OrbitRows.word (fun i => (u i).orbit main) (fun i => (u i).walk main)
    (fun i => ((u i).tag main).element.val) (fun _ => rfl)
    (fun i => (u i).act) h.seed.degree (h.walk main) a ha

theorem offset :
    ∃ t : ∀ i, (u i).N.G, Scan.Table Γ (fun i => (u i).act (t i)) ∧
      ∀ i, (u i).N.action.act (t i) = (u i).N.action.act (((u i).rows main).tag (a i)) ∧
        (u i).x.f (t i) = ((u i).rows main).source (a i) := by
  obtain ⟨s,hs,eq⟩ := h.selected main
  exact ⟨_,h.conjugated s _ hs (h.rep main a ha),fun i =>
    (u i).w.silent.congr (u i).x.cocycle ((u i).tag_eq main (a i) (s i) (eq i))⟩

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
