module

public import Isomorphism.LogSquared.ModelRAM.Validate

@[expose] public section

/-! # Returning the first successful row with an explicit fallback -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {X : α → Type} {f : ∀ i, X i → Bits} {l : ∀ i, List (X i)}

theorem first_value (h : Archive.Visible Γ f l)
    (q : ∀ i, X i → Bool) (d : ∀ i, X i) (hd : Word Γ (fun i => f i (d i)))
    (b : Num (Γ.bindFin (fun i => (l i).length))
      (fun z => bit (q z.1 ((l z.1).get z.2) = true))) :
    Word Γ (fun i => f i (((l i).find? (q i)).getD (d i))) := by
  let P := fun i => (l i).find? (q i) = none
  have test := find_none (l := l) (q := q) h.count b
  apply cases_word (P := P) test
  · apply (hd.reindex Subtype.val).congr
    intro z
    rw [show (l z.val).find? (q z.val) = none from z.property]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  let g := fun i => ((l (e i)).find? (q (e i))).getD (d (e i))
  have ok (i) : (l (e i)).find? (q (e i)) = some (g i) := by
    unfold g
    cases hs : (l (e i)).find? (q (e i)) with
    | some _ => rfl
    | none => exact (i.property hs).elim
  choose j hj hit miss using fun i => firstIndex (ok i)
  refine Word.congr ((h.reindex e).first (fun i => q (e i)) ?_ j hit miss)
    (fun i => congrArg (f (e i)) (hj i))
  exact b.pull (Δ := (Γ.reindex e).bindFin fun i => (l (e i)).length) (fun z => ⟨e z.1,z.2⟩) id (by rintro (_|_) _ <;> rfl)

end GI.LogSquared.Wide.Wire.ModelPlay
end
