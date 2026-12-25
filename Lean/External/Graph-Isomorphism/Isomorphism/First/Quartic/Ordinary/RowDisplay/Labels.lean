module

public import Isomorphism.First.Quartic.Ordinary.RowDisplay.Selected
public import GIMachine.First.Image.Membership
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Canonical grouping of equal row kernels

The ordered generators of a row kernel act faithfully on the cover.
Testing subgroup inclusion in both directions decides equality even
when the generators themselves differ. The first equal row is exactly
the label chosen by the canonical grouping.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Linked

variable (p : Panel)

theorem label_hit (a : Fin p.k) :
    p.x.P.original.rowKernel a = p.x.P.original.rowKernel (p.x.labels.label a) :=
  p.x.input.S.first_kernel p.x.input.equalRows p.x.input.detects a

theorem label_le (a b : Fin p.k)
    (he : p.x.P.original.rowKernel a = p.x.P.original.rowKernel b) :
    p.x.labels.label a ≤ b :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ b,(p.x.input.detects a b).mpr he⟩)

theorem grouped_at (g : p.Q) (a : Fin p.k) :
    (p.grouped.x.P.rows g) a =
      if p.x.labels.label a = a then p.x.labels.label ((p.x.P.rows g) a) else a := by
  change p.x.labels.action.toPerm g a = _
  rw [RightAction.toPerm_apply]
  change (if p.x.labels.label a = a then
    p.x.labels.label ((RightAction.ofPerm p.x.P.rows).act a g⁻¹) else a) = _
  rw [← RightAction.toPerm_apply,RightAction.toPerm_ofPerm]

namespace Known

variable {α : Type} {Γ : Formula.Context α} {p : α → Panel} (h : Known Γ p)
include h

theorem kernel_le (a b : ∀ i, Fin (p i).k)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Num Γ (fun i => bit ((p i).x.P.original.rowKernel (a i) ≤
      (p i).x.P.original.rowKernel (b i))) := by
  apply ((h.rowGens a ha).included (h.rowGens b hb) h.degree).congr
  intro i
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective (p i).x.faithful,
    Input.rowGens_eq,Input.rowGens_eq]
  rfl

theorem label (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((p i).x.labels.label (a i)).val) := by
  let n := fun i => (p i).k
  have g := h.liftFin n
  have hi := Num.finIndex Γ n
  have test := bit_and (g.kernel_le (fun j => a j.1) Sigma.snd (ha.liftFin n) hi)
    (g.kernel_le Sigma.snd (fun j => a j.1) hi (ha.liftFin n))
  refine firstFin (p := fun i b => (p i).x.P.original.rowKernel (a i) =
    (p i).x.P.original.rowKernel b) h.rows ?_ _ (fun i => (p i).label_hit (a i)) ?_
  · exact test.congr fun _ => congrArg bit (propext le_antisymm_iff.symm)
  intro i b hb he
  exact (Nat.not_le.mpr hb) ((p i).label_le (a i) b he)

theorem grouped_number (g : ∀ i, (p i).Q)
    (hg : Scan.Table Γ (fun i => (p i).v (g i)))
    (a : ∀ i, Fin (p i).k) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((p i).grouped.x.P.rows (g i) (a i)).val) := by
  have hm := h.label (fun i => (p i).x.P.rows (g i) (a i))
    ((h.row g hg).apply (j := a) ha)
  apply ((h.label a ha).iteEq ha hm ha).congr
  intro i
  simp only [(p i).grouped_at,Fin.val_inj]
  split <;> rfl

theorem grouped : Known Γ (fun i => (p i).grouped) := by
  refine ⟨h.parameter,h.degree,h.topDegree,h.rows,h.marks,h.cover,h.top,h.numbered,
    h.action,?_,?_⟩
  · intro β Δ e inc y hy
    exact (h.weaken inc).label _ (h.ownerAt inc y hy)
  intro β Δ e inc g hg
  let n := fun j => (p (e j)).k
  exact Scan.table (h.rows.weaken inc) (((h.weaken inc).liftFin n).grouped_number
    (fun r => g r.1) (hg.liftFin n) Sigma.snd (Num.finIndex Δ n))

end Known
end GI.Quartic.OrdinaryRAM.Regular.Rows.Panel

