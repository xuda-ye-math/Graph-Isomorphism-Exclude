module

public import GIReduce.Table.Fixed.Coordinates.Recognize

@[expose] public section

/-!
# The exact order of a numbered factor

The quotient enumeration selects one lift of each element. Its order
comes from the positions of the regular orbit traversal. A conjugated
lift and a prospective target have the same image precisely when their
quotient belongs to the lower subgroup.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Number

open GI.Tables.Fixed

theorem elements_order {T : Type} [Group T] [DecidableEq T] [Finite T]
    (l : List T) (n : ℕ) (hl : listGroup l = ⊤) (hn : Nat.card T = n) :
    Numbering.elements l n = List.ofFn (Numbering.number l n hl hn).symm := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact (Nat.card_fin _).symm.trans
      ((Nat.card_congr (Numbering.lookup l n hl hn).symm).trans hn)
  intro i h _
  rw [List.getElem_ofFn, Equiv.eq_symm_apply]
  exact Fin.ext (List.get_idxOf (Numbering.distinct l n) ⟨i,h⟩)

variable {H : Type} [Group H] {d s : ℕ} {x : Joint.Section d s H} (w : x.Seed)

abbrev project : w.K →* w.T := x.project.subgroupMap w.K

def ordered (l : List w.K) : Prop :=
  l.map (project w) = List.ofFn w.number.symm

theorem ordered_of_elements (l : List w.K)
    (he : l.map (project w) =
      (letI := w.equality; Numbering.elements w.generators w.order)) :
    ordered w l := by
  let := w.equality
  let : Finite H := Finite.of_injective x.base.action x.base.injective
  unfold ordered
  rw [he]
  exact elements_order _ _ w.generates w.exact_order.symm

variable {w} {l : List w.K} (h : ordered w l)

include h in
theorem size : l.length = w.order := by
  have he := congrArg List.length h
  rwa [List.length_map, List.length_ofFn] at he

def entry (i : Fin w.order) : w.K := l.get (i.cast (size h).symm)

theorem projects (i : Fin w.order) : project w (entry h i) = w.number.symm i := by
  have hi : i.val < (l.map (project w)).length := by rw [List.length_map, size h]; exact i.isLt
  have he := List.getElem_of_eq h hi
  rw [List.getElem_map, List.getElem_ofFn] at he
  exact he

def hit (g : H) (i j : Fin w.order) : Prop :=
  g⁻¹ * (entry h i).val.val * g / (entry h j).val.val ∈ x.B

theorem hit_iff (g : H) (δ : MulAut w.T) (hf : ∀ t, (δ t).val = x.shift g t.val)
    (i j : Fin w.order) :
    hit h g i j ↔ w.number.permCongr δ.toEquiv i = j := by
  rw [Equiv.permCongr_apply, ← Equiv.eq_symm_apply, ← projects h i, ← projects h j,
    ← Subtype.val_inj]
  change _ ↔ (δ (project w (entry h i))).val = _
  rw [hf]
  change _ ↔ x.shift g (x.project (entry h i).val) = x.project (entry h j).val
  rw [← x.move_project, ← Subtype.val_inj]
  change _ ↔ QuotientGroup.mk' x.B (MulAut.conjNormal g⁻¹ (entry h i).val).val =
    QuotientGroup.mk' x.B (entry h j).val.val
  rw [MulAut.conjNormal_apply, inv_inv]
  exact QuotientGroup.eq_iff_div_mem.symm

end GI.RAM.First.Affine.Chart.Number
