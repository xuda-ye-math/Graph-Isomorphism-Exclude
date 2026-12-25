module

public import Isomorphism.LogSquared.PerfectRAM.Index
public import GIMachine.Quartic.Affine.Nonprincipal.Embedding

@[expose] public section

/-! # Reading a representative of the marked image in the leaf -/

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


open GI.LogSquared.Affine (listed table)
open GI.RAM.First.Quartic.Inflation.Affine.Seed.Regular (entry project_entry)

open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
variable (hp : Num Γ (fun i => (Scales.mk (u i).d).P))
    (hs : ∀ i, (u i).w.order ((u i).label (j i)) ≤
      Seed.cap (u i).d GI.LogSquared.Chief.tablePower)

include h hj hp hs

theorem selected_index (main : GI.CFSG) :
    Num Γ (fun i => ((u i).w.enumerate ((u i).label (j i))
      (listed (u i).w ((u i).label (j i)) main).element).val) := by
  apply index (fun i => (u i).display (j i))
    (fun i => (u i).w.enumerate ((u i).label (j i))) _
    (h.image_order j hj hp hs) (h.display j hj).1 _ (h.marked j hj hp hs main)
  simp only [List.ofFn_eq_map]
  exact h.image_roster j hj hp hs

theorem small_lift (main : GI.CFSG) :
    ∃ t : ∀ i, (u i).lift (j i),
      Scan.Table Γ (fun i => (u i).act (t i).val) ∧
      ∀ i, (u i).projection (j i) (t i) =
        (listed (u i).w ((u i).label (j i)) main).element := by
  let k := fun i => (u i).w.enumerate ((u i).label (j i))
    (listed (u i).w ((u i).label (j i)) main).element
  refine ⟨fun i => entry (u i).w ((u i).label (j i)) (k i),
    h.seed.representative _ (h.factorGens j hj) (h.image_order j hj hp hs) k
      (h.selected_index j hj hp hs main),?_⟩
  intro i
  rw [Source.projection,project_entry]
  exact Equiv.symm_apply_apply _ _

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
