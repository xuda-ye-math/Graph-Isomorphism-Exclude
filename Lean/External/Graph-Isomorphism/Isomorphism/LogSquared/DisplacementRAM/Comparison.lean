module

public import Isomorphism.LogSquared.DisplacementRAM.Seed

@[expose] public section

/-! # Comparing arbitrary conjugates in the full leaf group -/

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

namespace Source
variable (u : Source) (main : GI.CFSG)

def conjugated (t g : u.N.G) := g⁻¹ * t * g

theorem image_of (t : u.N.G) (ht : u.w.q t = (u.tag main).element.val) (g : u.N.G) :
    u.w.q (u.conjugated t g) = (u.tag main).image g := by
  rw [conjugated,map_mul,map_mul,map_inv,ht]
  rfl

theorem test (t : u.N.G) (ht : u.w.q t = (u.tag main).element.val) (g f : u.N.G) :
    u.act (u.conjugated t g) * (u.act (u.conjugated t f))⁻¹ ∈ listGroup (u.w.lower.gens.map u.act) ↔
      (u.tag main).image g = (u.tag main).image f := by
  rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem u.view.faithful,
    u.w.lower.generated,← div_eq_mul_inv,← u.image_of main t ht,← u.image_of main t ht]
  exact QuotientGroup.eq_iff_div_mem.symm

end Source

namespace Data

variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h

theorem conjugated (t g : ∀ i, (u i).N.G) (ht : Scan.Table Γ (fun i => (u i).act (t i)))
    (hg : Scan.Table Γ (fun i => (u i).act (g i))) :
    Scan.Table Γ (fun i => (u i).act ((u i).conjugated (t i) (g i))) := by
  have n := h.seed.degree
  apply Word.congr (((hg.inv n).mul ht n).mul hg n)
  intro i
  simp only [Source.conjugated,map_mul,map_inv]

theorem same :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => Marker.moves (u i).w)
      (fun i => ((u i).tag main).element.val) (fun i => (u i).act) := by
  obtain ⟨t,ht,eq⟩ := h.selected main
  intro β Δ e r hr a b ha hb
  have H := h.pull e r hr
  have first := H.conjugated (fun i => t (e i)) a (ht.pull e r hr) ha
  have last := H.conjugated (fun i => t (e i)) b (ht.pull e r hr) hb
  apply (H.seed.lo.member (first.mul (last.inv H.seed.degree) H.seed.degree) H.seed.degree).congr
  intro i
  exact congrArg bit (propext ((u (e i)).test main _ (eq (e i)) _ _))

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
