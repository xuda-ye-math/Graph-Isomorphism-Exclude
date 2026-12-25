module

public import Isomorphism.First.Enumeration.Mixed.Selection.Forest

@[expose] public section

/-!
# The first passing seed in the full ordered search
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

private theorem first {X : Type} (l : List X) (x : X) (h : 0 < l.length) :
    l.get ⟨0,h⟩ = l.headD x := by
  cases l with
  | nil => contradiction
  | cons => rfl

variable {α : Type} {Γ : Context α} {A : α → Board}

theorem blank (hn : Num Γ (fun i => (A i).n)) : Shown Γ A (fun _ => ∅) := by
  apply Shown.make hn
  exact (Num.const _ 0).congr fun z => (bit_false (Finset.notMem_empty _)).symm

theorem initial {l : ∀ i, List (Finset (A i).X)} (h : Cover.Roster Γ A l)
    (hn : Num Γ (fun i => (A i).n)) : Shown Γ A (fun i => (l i).headD ∅) := by
  let P := fun i => 0 < (l i).length
  apply cases_word (leBit (Num.const Γ 1) (Archive.Visible.count h))
  · let e := @Subtype.val α P
    exact (Archive.Visible.get (Archive.Visible.reindex h e) (fun z => ⟨0,z.property⟩)
      (Num.const _ 0)).congr fun z => congrArg _ (first (l z.val) ∅ z.property)
  let e := @Subtype.val α (fun i => ¬ P i)
  apply (blank (A := A ∘ e) (hn.reindex e)).congr
  intro z
  have r : (l z.val).length = 0 := Nat.eq_zero_of_not_pos z.property
  change (A z.val).code ∅ = (A z.val).code ((l z.val).headD ∅)
  rw [List.length_eq_zero_iff.mp r]
  rfl

theorem Input.choose {u : α → World} (h : Input Γ u) :
    Shown Γ (fun i => (u i).B) (fun i => (u i).output) :=
  initial h.options h.degree

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
