module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Panels.Cover

@[expose] public section

/-!
# Projecting a product cover to its two blocks

A reduced generating list need not be a list of the old generators
with their old indices. Read both blocks directly, then transport any
of the original action columns along the appropriate projection.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open Aligned.Common (reduced_list subgroup_list)

variable {α β : Type} {Γ : Context α} {d m l s k n : α → ℕ}
    {G H Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] [∀ i, Group (Q i)]
    {D : ∀ i, Linked.Window (Q i) (k i) (n i)}

namespace BlockAction

open First.Quartic.Inflation.Affine.Principal.SumRows

theorem split {B : α → Type} (L : ∀ i, List (B i)) (u : ∀ i, B i → Perm (m i))
    (v : ∀ i, B i → Perm (l i)) (hm : Num Γ m) (hl : Num Γ l)
    (hw : PermList Γ (fun i => (L i).map fun g => disjoint (u i g) (v i g))) :
    PermList Γ (fun i => (L i).map (u i)) ∧ PermList Γ (fun i => (L i).map (v i)) := by
  let w := fun i g => disjoint (u i g) (v i g)
  refine ⟨Atom.Pointwise.left_list L u w hm hl hw (fun _ _ => left _ _),?_⟩
  let a := fun i => (L i).length
  have hc := Atom.Probe.count (l := L) (f := w) hw
  have he := Atom.Probe.entries (l := L) (f := w) hw (hm.add hl)
  let t := fun z : Σ i, Fin (a i) => l z.1
  have hs := (hm.liftFin a).liftFin t
  have hj := Num.finIndex (Γ.bindFin a) t
  apply Atom.Probe.mapTables (l := L) v hc
  apply Scan.table (hl.liftFin a)
  apply (((he.liftFin t).apply (j := fun z => Fin.natAdd (m z.1.1) z.2)
    (hs.add hj)).sub hs).congr
  intro z
  simp only [w,right,Fin.val_natAdd,Nat.add_sub_cancel_left]

end BlockAction

theorem Column.after {A : α → Type} [∀ i, Group (A i)]
    {M : ∀ i, Numbered (d i) (m i) (G i)} {v : ∀ i, G i →* Perm (s i)}
    (h : Column Γ M v) (L : ∀ i, List (A i)) (p : ∀ i, A i →* G i)
    (hl : PermList Γ (fun i => (L i).map ((M i).action.comp (p i)))) :
    PermList Γ (fun i => (L i).map ((v i).comp (p i))) := by
  have hw : PermList Γ (fun i => ((L i).map (p i)).map (M i).action) := by
    apply Word.congr hl
    intro i
    simp only [List.map_map]
    rfl
  apply Word.congr (h.transfer (fun i => (L i).map (p i)) hw)
  intro i
  simp only [List.map_map]
  rfl

namespace Panels

variable {P : ∀ i, Panel (D i) (G i)} {R : ∀ i, Panel (D i) (H i)}
    {M : ∀ i, Numbered (d i) (m i) (G i)} {N : ∀ i, Numbered (d i) (l i) (H i)}
    {U : ∀ i, Numbered (d i) (s i) (Q i)} (h : Panels Γ P R M N U)
include h

theorem blocks :
    PermList Γ (fun i => ((P i).numbering (R i) (M i) (N i) (U i)).gens.map
      ((M i).action.comp ((P i).left (R i)))) ∧
    PermList Γ (fun i => ((P i).numbering (R i) (M i) (N i) (U i)).gens.map
      ((N i).action.comp ((P i).right (R i)))) :=
  BlockAction.split (fun i => ((P i).numbering (R i) (M i) (N i) (U i)).gens)
    (fun i => (M i).action.comp ((P i).left (R i)))
    (fun i => (N i).action.comp ((P i).right (R i)))
    h.left.degree h.right.degree h.cover

theorem data :
    PairData Γ (fun i => (P i).paired (R i) (M i) (N i) (U i)) := by
  let L := fun i => ((P i).numbering (R i) (M i) (N i) (U i)).gens
  let a := fun i => (P i).left (R i)
  let b := fun i => (P i).right (R i)
  have ht := h.left.after L a h.blocks.1
  refine ⟨h.parameter,h.left.degree.add h.right.degree,h.rows.degree,h.rows.size,h.first.size,
    h.cover,ht,h.numbered,?_,?_,h.incidence⟩
  · have hw := h.rows.transfer (fun i => (U i).reduced.gens) h.numbered
    apply Word.congr hw
    intro i
    change _ = (Codec.permutation _).list.put
      ((U i).reduced.gens.map (RightAction.ofPerm (D i).rows).toPerm)
    rw [RightAction.toPerm_ofPerm]
  intro r
  by_cases e : r = 0
  · apply Word.congr (h.first.after L a h.blocks.1)
    intro i
    simp only [Paired.B,Panel.paired,Panel.twin,ite_eq_left e,RightAction.toPerm_ofPerm]
    rfl
  apply Word.congr (h.second.after L b h.blocks.2)
  intro i
  simp only [Paired.B,Panel.paired,Panel.twin,ite_eq_right e,RightAction.toPerm_ofPerm]
  rfl

end Panels
end GI.RAM.Quartic.Focus


