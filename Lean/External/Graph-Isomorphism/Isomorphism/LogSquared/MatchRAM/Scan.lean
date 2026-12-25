module

public import Isomorphism.LogSquared.MatchRAM.Answer

@[expose] public section

/-! # The total ordered scan on an unannotated input list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay

variable {a : α → Deck}

theorem scan (w : Ready Γ a) :
    Word Γ (fun i => resultCode (Models.scan (a i).rows)) := by
  apply cases_word (empty_scan w)
  · apply (Word.const _ []).congr
    intro i
    rw [i.property]
    rfl
  let f := @Subtype.val α (fun i => ¬Models.scan (a i).rows = none)
  have ex (i) : ∃ y, Models.scan (a (f i)).rows = some y :=
    Option.ne_none_iff_exists'.mp i.property
  choose y e using ex
  have d := w.reindex f
  have p := chosen_parameter (y := y) d e
  have q := chosen_family (y := y) d e
  apply ((Word.const _ [true]).append (p.append q)).congr
  intro i
  change _ = resultCode (Models.scan (a (f i)).rows)
  rw [e]
  rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
