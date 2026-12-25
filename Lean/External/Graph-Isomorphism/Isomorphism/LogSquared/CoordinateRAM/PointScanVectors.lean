module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRosterLive
public import Isomorphism.LogSquared.CoordinateRAM.PointScanWeight

@[expose] public section

/-! # Read the exact cardinality of the natural vector space -/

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



def scanVectors (d : Deck) : ℕ :=
  match Models.scan d.rows with
  | none => 1
  | some y => (y.1.val.p ^ y.1.val.a) ^ y.1.val.m

theorem vectorsOfScan (w : Ready Γ a) : Num Γ (fun i => scanVectors (a i)) := by
  apply cases_word (empty_scan w)
  · apply Num.congr (Num.const _ 1)
    intro i
    simp only [scanVectors,i.property]
  let f := @Subtype.val α (fun i => ¬Models.scan (a i).rows = none)
  have ex (i) : ∃ y, Models.scan (a (f i)).rows = some y :=
    Option.ne_none_iff_exists'.mp i.property
  choose y e using ex
  have d := w.reindex f
  have p := parse (b := fun i => (y i).1.val) (chosen_parameter (y := y) d e)
  let j := fun i => (y i).1
  have t := space d.rows.count j p
  apply Num.congr t.row_count
  intro i
  rw [Format.size_eq]
  change _ = scanVectors (a (f i))
  simp only [scanVectors,e i]
  rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
