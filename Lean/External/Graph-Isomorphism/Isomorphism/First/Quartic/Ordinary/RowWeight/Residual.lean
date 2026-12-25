module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Panel

@[expose] public section

/-!
# Residual generators at an arbitrary visible level

The filtration of the whole top kernel uses the identity quotient and
the empty denominator. Even when the requested level exceeds the height,
reading the final stored column gives the prescribed residual list.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.Quartic.Aligned.Common.Schedule.Iteration
open GI.Faithful GI.Service

abbrev kernelTask (p : Panel) [DecidableEq p.G] [Finite p.G] : Task where
  v := p.onKernel
  H := p.x.P.top.ker
  π := MonoidHom.id _
  onto := Function.surjective_id
  s := p.x.roots
  hs := p.x.roots_eq
  k := []
  hk := by simp [listGroup]

namespace Known

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel}
    [∀ i, DecidableEq (p i).G] [∀ i, Finite (p i).G] (h : Known Γ p)
include h

theorem residual (o : Operations) {t : α → ℕ} (ht : Num Γ t) :
    Shown Γ (fun i => (p i).onKernel) (fun i => (p i).x.residualList (t i)) := by
  let x := fun i => (p i).kernelTask
  obtain ⟨hc,hw⟩ := GI.RAM.Quartic.Aligned.Common.Schedule.Iteration.filtration (advances o)
    x h.degree h.kernel_roots (PermList.empty (fun i => (p i).m))
  exact atColumn x (fun i => (x i).R.levels) (fun i => (x i).R.track) hw _
    (Cap.minimum ht hc) (fun _ => min_le_right _ _)

omit [∀ i, Finite (p i).G] in
theorem mark_list (l : ∀ i, List (p i).x.P.top.ker)
    (hl : Shown Γ (fun i => (p i).onKernel) l) :
    PermList Γ (fun i => (l i).map ((p i).points.comp (p i).x.P.top.ker.subtype)) := by
  have hv : PermList Γ (fun i => ((l i).map (p i).x.P.top.ker.subtype).map (p i).u) := by
    apply Word.congr hl
    intro i
    simp only [kernel_act,List.map_map]
    rfl
  apply Word.congr (h.on_marks _ hv)
  intro i
  simp only [List.map_map]
  rfl

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

