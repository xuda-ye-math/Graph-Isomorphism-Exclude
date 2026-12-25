module

public import Isomorphism.LogSquared.MarkedRAM.Source
public import GIMachine.Quartic.Affine.Seed.Wreath

@[expose] public section

/-!
# The chart based at the orbit of the identity label

Recover the distinguished orbit from the visible label test.
For a row letter, conjugate the entry into this fixed stabilizer
by the transports to its source and destination. The image then
uses the same numbered stabilizer action as the matrix scan.
-/

noncomputable section

set_option autoImplicit false

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide

open GI.RAM.Quartic.Focus

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem base : Num Γ (fun i => (u i).base.val) := by
  have one : Scan.Table Γ (fun i => Jobs.cover (u i).N 1) := by
    simpa only [map_one] using Scan.Table.identity h.seen.seed.degree
  exact h.seen.orbits.parent _ (h.seen.seed.index (fun _ => 1) one)

theorem actionColumn : Column Γ (fun i => (u i).projected) (fun i => (u i).topAction) :=
  ⟨h.seen.basic.degree,h.seen.count,h.seen.top_gens,h.seen.outer_map⟩

theorem transfer (i : ∀ a, (u a).Orbit) (hi : Num Γ (fun a => (i a).val))
    (g : ∀ a, (u a).N.G) (hg : Scan.Table Γ (fun a => Jobs.cover (u a).N (g a))) :
    Scan.Table Γ (fun a => (u a).embed (u a).base ((u a).transfer (i a) (g a))) := by
  have left := h.seen.send (fun a => (u a).base) i h.base hi
  have right := h.seen.send (fun a => (u a).base)
    (fun a => (u a).L.action.act (i a) (g a)) h.base (h.seen.moved i hi g hg)
  apply Word.congr ((left.mul hg h.seen.seed.degree).mul (right.inv h.seen.seed.degree) h.seen.seed.degree)
  intro a
  simp only [Source.transfer,GI.Vector.Affine.Job.Seed.orbitRoute,
    Source.embed,ShortPerfect.Source.embed,MonoidHom.comp_apply,Subgroup.subtype_apply,map_mul,map_inv]

variable (hw : Scale Γ u)
include hw

theorem blockWidth : Num Γ (fun i => (u i).blockWidth) :=
  h.seen.degree hw.main hw.power hw.degree (fun i => (u i).base) h.base

theorem chartDegree : Num Γ (fun i => (u i).dim) :=
  h.seen.basic.degree.add (h.seen.count.add (h.seen.count.mul (h.blockWidth hw)))

theorem letter (i : ∀ a, (u a).Orbit) (hi : Num Γ (fun a => (i a).val))
    (g : ∀ a, (u a).N.G) (hg : Scan.Table Γ (fun a => Jobs.cover (u a).N (g a))) :
    Scan.Table Γ (fun a => (u a).origin.perm (u a).main (u a).base ((u a).transfer (i a) (g a))) :=
  h.seen.perm hw.main hw.power hw.degree (fun a => (u a).base) h.base _ (h.transfer i hi g hg)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.MarkedChart
end
