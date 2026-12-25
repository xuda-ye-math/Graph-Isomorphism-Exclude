module

public import Isomorphism.LogSquared.PerfectRAM.Compare

@[expose] public section

/-! # The ordered orbit of the marker without listing a large factor -/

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
open GI.RAM.First.Affine.Chart.Seed (Matches stages)

open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
variable (hp : Num Γ (fun i => (Scales.mk (u i).d).P))

variable (hd : Num Γ (fun i => (u i).d))
include h hj hp hd

theorem same_mark (main : GI.CFSG) :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => localAction (u i).w ((u i).label (j i)))
      (fun i => ((u i).marker (j i) main).element) (fun i => (u i).loop (j i)) := by
  obtain ⟨t,ht,eq⟩ := h.marker j hj hp main hd
  intro β Δ e r hr g f hg hf
  let H := h.pull e r hr
  have lo : PermList Δ (fun a => (u (e a)).w.lower.gens.map ((u (e a)).act)) :=
    Word.pull h.seed.lo e r hr
  have left := H.moved_word (fun a => j (e a)) (fun a => t (e a)) (ht.pull e r hr) g hg
  have right := H.moved_word (fun a => j (e a)) (fun a => t (e a)) (ht.pull e r hr) f hf
  have n := H.seed.degree
  apply (lo.member (left.mul (right.inv n) n) n).congr
  intro i
  exact congrArg bit (propext ((u (e i)).compare _ _ _ (eq (e i)) (g i) (f i)))

theorem traversal (main : GI.CFSG) :
    PermList Γ (fun i => ((u i).marker (j i) main).words.map ((u i).loop (j i))) := by
  let _ : ∀ i, DecidableEq ((u i).image (j i)) :=
    fun i => (u i).w.imageEq ((u i).label (j i))
  refine stages (G := fun i => ↥((u i).fixer (j i))) (X := fun i => ↥((u i).image (j i)))
    (fun i => localAction (u i).w ((u i).label (j i)))
    (fun i => ((u i).marker (j i) main).element) (fun i => (u i).loop (j i))
    (fun i => (u i).loops (j i)) h.seed.degree
    (Sweep.Rank.num_power hd GI.LogSquared.ShortClass.degreePower) (h.loops j hj) ?_
    (h.same_mark j hj hp hd main)
  intro i
  have b := ((u i).marker (j i) main).size_le
  rw [Marker.letters,List.length_map] at b
  exact b

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
