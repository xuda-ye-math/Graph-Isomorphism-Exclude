module

public import Isomorphism.LogSquared.DisplacementRAM.Vectors

@[expose] public section

/-! # Transversals in the action on the marked class -/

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

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

namespace Data


variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h


variable (a : ∀ i, ((u i).orbit main).Index) (ha : Num Γ (fun i => (a i).val))
include ha


theorem moved (g : ∀ i, (u i).N.G) (hg : Scan.Table Γ (fun i => (u i).act (g i))) :
    Num Γ (fun i => (((u i).rows main).action.act (a i) (g i)).val) := by
  apply (((h.action main g hg).inv (h.count main)).apply (j := a) ha).congr
  intro i
  rw [← map_inv,RightAction.toPerm_apply,inv_inv]

theorem matchesAt :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => ((u i).rows main).action) a
      (fun i => (u i).act) := by
  intro β Δ e r he g f hg hf
  let t := h.pull e r he
  let b := fun z => a (e z)
  have hb := ha.pull e r he
  exact (bit_eq_num (t.moved main b hb g hg) (t.moved main b hb f hf)).congr
    fun _ => congrArg bit (propext Fin.val_inj)

theorem transversal (l : ∀ i, List (u i).N.G)
    (hl : PermList Γ (fun i => (l i).map (u i).act)) :
    PermList Γ (fun i => (Sift.orbitReps ((u i).rows main).action (a i) (l i)).map (u i).act) ∧
    PermList Γ (fun i => (Sift.stabilizerList ((u i).rows main).action (a i) (l i)).map (u i).act) :=
  GI.RAM.QuarticProjection.Cyclic.transversal (ρ := fun i => ((u i).rows main).action)
    (x := a) (u := fun i => (u i).act) l h.seed.degree
    ((h.count main).congr (fun _ => (Fintype.card_fin _).symm)) (h.matchesAt main a ha) hl

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
