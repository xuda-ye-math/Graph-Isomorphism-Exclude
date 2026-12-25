module

public import GIMachine.Quartic.Affine.Inspect.Layer

@[expose] public section

/-!
# Branch tests on a visible layer center

The commutant lies in the layer center. Equality can therefore be
decided by two elimination ranks without enumerating automorphisms.
The label alternative uses the first primitive projection in order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Inspect

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open scoped IsMulCommutative

namespace Layer

variable (z : Layer)

theorem central_rank :
    Module.finrank (ZMod z.p) (rowSpan (ZMod z.p) (z.M.centerRows z.l)) ≤
      Module.finrank (ZMod z.p) (rowSpan (ZMod z.p) z.M.commutingRows) ↔ z.central := by
  rw [z.M.centerRows_span,z.M.commutingRows_span,central,Frame.centralTest_iff]
  have hs : (z.M.action.intertwiners ⊤).toSubmodule ≤ z.B.toSubmodule := z.hle
  exact ⟨fun h => (Submodule.eq_of_le_of_finrank_le hs h).ge,
    fun h => Submodule.finrank_mono (show z.B.toSubmodule ≤
      (z.M.action.intertwiners ⊤).toSubmodule from h)⟩

theorem labels_ne [Nontrivial (Label z.B)] : Solvable.labels z.c ≠ [] := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Label z.B))
  intro he
  have hb := Solvable.labels_full z.c b
  rw [he] at hb
  exact List.not_mem_nil hb

def first [Nontrivial (Label z.B)] : Label z.B := (Solvable.labels z.c).head z.labels_ne

end Layer

namespace Ready

variable {α : Type} {Γ : Context α} {z : α → Layer} (h : Ready Γ z)

include h

theorem small : Num Γ (fun a => Image.bit (Subsingleton (Label (z a).B))) := by
  apply (Image.bit_isZero (h.visible.cardinal.sub (Num.const Γ 1))).congr
  intro a
  rw [Nat.sub_eq_zero_iff_le,Fintype.card_le_one_iff_subsingleton]

theorem central : Num Γ (fun a => Image.bit (z a).central) := by
  let c := fun a => (z a).M.coords.endomorphisms
  have hw := h.data.centerRows (fun a => (z a).view) (fun a => (z a).l) h.list
  have h₁ := Elimination.dimension (xs := fun a => (z a).M.centerRows (z a).l)
    c h.data.prime h.data.endWidth hw
  have h₂ := Elimination.dimension (xs := fun a => (z a).M.commutingRows)
    c h.data.prime h.data.endWidth h.data.commutingRows
  apply (Image.bit_isZero (h₁.sub h₂)).congr
  intro a
  rw [Nat.sub_eq_zero_iff_le,(z a).central_rank]

theorem first [∀ a, Nontrivial (Label (z a).B)] :
    Word Γ (fun a => Elimination.row (z a).M.coords.endomorphisms.tests
      (z a).first.val.val) := by
  let xs := fun a => Solvable.labels (z a).c
  let j := fun a => (⟨0,by rw [List.length_map]; exact List.length_pos_of_ne_nil (z a).labels_ne⟩ : Fin ((xs a).map Subtype.val).length)
  apply (Elimination.row_at h.visible.width h.visible.labels (i := j) (Num.const Γ 0)).congr
  intro a
  refine Eq.trans ?_ (row_eq (z a).M.coords.endomorphisms _ _
    ((z a).M.centerRows_span (z a).l) (z a).first.val)
  change _ = Elimination.row (z a).c.tests (z a).first.val
  simp only [j,xs,Layer.first,List.get_eq_getElem,List.getElem_map,List.head_eq_getElem]

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Inspect
