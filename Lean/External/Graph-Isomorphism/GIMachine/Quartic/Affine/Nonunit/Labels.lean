module

public import GIMachine.Quartic.Solvable.Inspect.Nonunit
public import GIMachine.Quartic.Affine.Nonunit.Selection
public import GIMachine.Quartic.Affine.Nonunit.Embedding

@[expose] public section

/-!
# Reading the first label of a nontrivial decomposition

The list enumerated by inspection has no repetitions. Its length thus
determines the exact field branch, independent of the ambient ring.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Visible

open Module GI.FiniteAlgebra GI.FiniteAlgebra.Solvable Formula Elimination First.Image

variable {α : Type} {Γ : Context α} {p e : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, CommRing (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    [∀ a, DecidableEq (A a)] [∀ a, Finite (A a)] [∀ a, IsReduced (A a)]
    {c : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (A a)}
    (h : Visible Γ c)
include h

theorem label_small :
    Num Γ (fun a => bit (Subsingleton (Label (A a)))) := by
  let _ : ∀ a, Fintype (Label (A a)) := fun a => labelType (Coordinates.fromBasis (c a))
  apply (bit_isZero (h.label_count.sub (Num.const _ 1))).congr
  intro a
  rw [Nat.sub_eq_zero_iff_le,Fintype.card_le_one_iff_subsingleton]

theorem label_head
    (hn : ∀ a, Solvable.labels (Coordinates.fromBasis (c a)) ≠ []) :
    Word Γ (fun a => row (Coordinates.fromBasis (c a)).tests
      ((Solvable.labels (Coordinates.fromBasis (c a))).head (hn a)).val) := by
  let xs := fun a => Solvable.labels (Coordinates.fromBasis (c a))
  let j := fun a => (⟨0,by rw [List.length_map]; exact List.length_pos_of_ne_nil (hn a)⟩ :
    Fin ((xs a).map Subtype.val).length)
  apply (row_at h.width h.labels (i := j) (Num.const Γ 0)).congr
  intro a
  simp only [j,xs,List.get_eq_getElem,List.getElem_map,List.head_eq_getElem]

end GI.RAM.Quartic.Nonunit.Visible
