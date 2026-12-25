module

public import GIMachine.First.Quartic.LabelScheme.Matches
public import GIMachine.First.Quartic.Restriction.Matrix
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Locating the first row with a given mark

Recover each label's action on the distinguished point from the paired
generator columns. The test and its first successful row are uniform
even if the side is empty or different rows have the same mark.
-/

noncomputable section

namespace GI.RAM.First.Quartic.TerminalPad

open GI.Tables GI.Tables.Label Formula Image Restriction
open GI.Faithful (Numbered)

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H I : α → Type}
    [∀ a, Group (H a)] {M K : ∀ a, Subgroup (H a)}
    {R : ∀ a, Numbered (d a) (s a) (H a)}
    (P : ∀ a, Point (M a) (K a)) (L : ∀ a, Side (H a) (I a))
    (x : ∀ a, Fin (P a).size)

theorem locate (h : LabelScheme.Actions Γ R (fun a => (P a).action))
    (ho : Num Γ (fun a => (P a).atPoint.val))
    (hl : Word Γ (fun a => side (R a) (L a)))
    (hx : Num Γ (fun a => (x a).val)) :
    Num Γ (fun a => bit ((P a).lookup (L a) (x a) = none)) ∧
      ∀ {β : Type} (e : β → α), (∀ b, (P (e b)).lookup (L (e b)) (x (e b)) ≠ none) →
        ∃ i : ∀ b, Fin (L (e b)).rows.length,
          Num (Γ.reindex e) (fun b => (i b).val) ∧ ∀ b,
            (P (e b)).lookup (L (e b)) (x (e b)) = some ((L (e b)).rows.get (i b)) := by
  let l := fun a => (L a).rows
  let n := fun a => (l a).length
  let q := fun a i => decide ((P a).mark (L a) i = x a)
  have hn := side_count hl
  have entry := (h.liftFin n).move (fun z => (L z.1).label ((l z.1).get z.2))
    (side_entries hl h.size) (fun z => (P z.1).atPoint) (ho.liftFin n)
  have test : Num (Γ.bindFin n) (fun z => bit (q z.1 ((l z.1).get z.2) = true)) := by
    apply (LabelScheme.bit_eq_num entry (hx.liftFin n)).congr
    intro z
    rw [Fin.val_inj]
    exact congrArg bit (propext ⟨fun r => decide_eq_true r, fun r => of_decide_eq_true r⟩)
  refine ⟨find_none (l := l) (q := q) hn test, ?_⟩
  intro β e good
  choose g hit using fun b => Option.ne_none_iff_exists'.mp (good b)
  have test' : Num ((Γ.reindex e).bindFin fun b => n (e b))
      (fun z => bit (q (e z.1) ((l (e z.1)).get z.2) = true)) := by
    apply test.pull (Δ := (Γ.reindex e).bindFin fun b => n (e b)) (fun z => ⟨e z.1,z.2⟩) id
    rintro (_|_) _ <;> rfl
  obtain ⟨i,hi,he⟩ := find_some (l := fun b => l (e b)) (q := fun b => q (e b))
    (hn.reindex e) test' (g := g) hit
  exact ⟨i,hi,fun b => (hit b).trans (congrArg some (he b).symm)⟩

end GI.RAM.First.Quartic.TerminalPad
