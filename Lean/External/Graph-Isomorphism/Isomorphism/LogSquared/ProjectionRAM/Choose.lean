module

public import Isomorphism.LogSquared.ProjectionRAM.Candidates

@[expose] public section

/-! # Find the first nonidentity tag whose complete orbit is short -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open GI.RAM.QuarticProjection.SingleExponential.Chief (SectionData ready Case)
open GI.RAM.QuarticProjection.Inflation.Chief (View)
open GI.RAM.First.Affine.Chart
namespace Selected
variable {x : α → Case}
open GI.Tables.Label.Columns
namespace Shown
variable (h : Shown Γ x)
include h

theorem short (hs : ∀ i, (x i).small) (u : ∀ i, Fin (x i).seed.order)
    (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => bit (Tags.Short (x i).w (x i).seed (u i))) := by
  have q := (h.orbit hs u hu).count (fun i => (x i).B.cover.generators_project)
  have a := h.view.reps.count.congr (fun _ => List.length_map _)
  have b := a.mul (Cap.fixed_power h.degree ShortClass.degreePower)
  apply (bit_and (bit_not (bit_isZero hu)) (bit_isZero (q.sub b))).congr
  intro i
  simp only [Tags.Short,Tags.orbit,Nat.sub_eq_zero_iff_le]

theorem index (hs : ∀ i, (x i).small) (main : GI.CFSG) :
    Num Γ (fun i => (Tags.pick (x i).w (x i).seed main).val.val) := by
  let n := fun i => (x i).seed.order
  let p := fun i => Tags.pick (x i).w (x i).seed main
  exact firstFin (p := fun i => Tags.Short (x i).w (x i).seed)
    (h.numbered hs).order ((h.liftFin n).short (fun z => hs z.1) Sigma.snd (Num.finIndex Γ n))
    (fun i => (p i).val) (fun i => (p i).property.1) (fun i => (p i).property.2)

theorem induced (hs : ∀ i, (x i).small) (main : GI.CFSG)
    (g : ∀ i, (x i).t.J.cover.group)
    (hg : Scan.Table Γ (fun i => (x i).context.base.action (g i))) :
    Scan.Table Γ (fun i => (Tags.small (x i).w (x i).seed main (hs i)).act
      ((x i).B.cover.project (g i))) :=
  (h.orbit hs (fun i => (Tags.pick (x i).w (x i).seed main).val) (h.index hs main)).table
    (fun i => (x i).B.cover.generators_project)
    (fun i => (x i).B.cover.project (g i)) ((h.numbered hs).table g hg)

end Shown
end Selected

end GI.LogSquared.ProjectionRAM
end
