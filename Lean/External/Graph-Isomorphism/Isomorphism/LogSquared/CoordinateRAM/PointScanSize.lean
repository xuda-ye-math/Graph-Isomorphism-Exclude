module

public import Isomorphism.LogSquared.CoordinateRAM.PointModel
public import GITheory.LogSquared.Models.NaturalCover

@[expose] public section

/-! # The ordered scan determines the full length of the covering table -/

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



def scanSize (d : Deck) : ℕ :=
  match Models.scan d.rows with
  | none => 1
  | some y => (model d y.1 y.2).n

theorem sizeOfScan (w : Ready Γ a) : Num Γ (fun i => scanSize (a i)) := by
  apply cases_word (empty_scan w)
  · apply Num.congr (Num.const _ 1)
    intro i
    simp only [scanSize,i.property]
  let f := @Subtype.val α (fun i => ¬Models.scan (a i).rows = none)
  have ex (i) : ∃ y, Models.scan (a (f i)).rows = some y :=
    Option.ne_none_iff_exists'.mp i.property
  choose y e using ex
  have d := w.reindex f
  have p := parse (b := fun i => (y i).1.val) (chosen_parameter (y := y) d e)
  have q := chosen_family (y := y) d e
  apply Num.congr (modelSize (j := fun i => (y i).1) d p (fun i => (y i).2) q)
  intro i
  change _ = scanSize (a (f i))
  simp only [scanSize,e i]

theorem coverSize (d : Deck) (y : Answer d.rows.length) (h : Models.Ready d.all y) :
    h.readCover.cover.elements.rows.length = (model d y.1 y.2).n := by
  rcases y with ⟨v,t⟩
  cases t <;> rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
