module

public import Isomorphism.LogSquared.CoordinateRAM.PointTrialLaw

@[expose] public section

/-! # Use the selected multiplication law or the trivial law on a miss -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a : α → Deck} {j : ∀ i, Trial (a i).rows.length}



open GI.LogSquared.Wide.Wire.CoordinatePlay.PointBoard
variable {b c e : α → ℕ}
def scanLaw (d : Deck) : Law :=
  match Models.scan d.rows with
  | none => fun _ _ _ => True
  | some y => law (model d y.1 y.2).rows

theorem lawOfScan (w : Ready Γ a)
    (hb : Num Γ b) (hc : Num Γ c) (he : Num Γ e) : Num Γ (fun i => bit (scanLaw (a i) (b i) (c i) (e i))) := by
  apply cases_word (empty_scan w)
  · apply Num.congr (Num.const _ (bit True))
    intro i
    simp only [scanLaw,i.property]
  let f := @Subtype.val α (fun i => ¬Models.scan (a i).rows = none)
  have ex (i) : ∃ y, Models.scan (a (f i)).rows = some y :=
    Option.ne_none_iff_exists'.mp i.property
  choose y e using ex
  have d := w.reindex f
  have p := parse (b := fun i => (y i).1.val) (chosen_parameter (y := y) d e)
  have q := chosen_family (y := y) d e
  apply Num.congr (modelLaw (j := fun i => (y i).1) d p (fun i => (y i).2) q (hb.reindex f) (hc.reindex f) (he.reindex f))
  intro i
  change _ = bit (scanLaw (a (f i)) _ _ _)
  simp only [scanLaw,e i]
  rfl

theorem coverLaw (d : Deck) (y : Answer d.rows.length) (h : Models.Ready d.all y) :
    law h.readCover.cover.elements.rows = law (model d y.1 y.2).rows := by
  rcases y with ⟨v,t⟩
  cases t <;> rfl


end GI.LogSquared.Wide.Wire.MatchPlay
end
