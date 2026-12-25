module

public import Isomorphism.LogSquared.CoordinateRAM.PointTrialRows

@[expose] public section

/-! # Read the ordered list of projections on both outcomes of the scan -/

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



def resultRows (d : Deck) : List d.G :=
  match Models.scan d.rows with
  | none => [1]
  | some y => trialList d y

theorem oneRow (w : Ready Γ a) : Items Γ a (fun _ => [1]) := by
  apply items
  apply Archive.visible (Num.const Γ 1)
  apply Word.congr (w.one.lift (fun _ => 1))
  rintro ⟨i,j⟩
  exact congrArg (a i).mark (List.mem_singleton.mp (List.get_mem [1] j)).symm

theorem scanRows (w : Ready Γ a) : Items Γ a (fun i => resultRows (a i)) := by
  apply cases_word (empty_scan w)
  · apply Word.congr (oneRow (w.reindex Subtype.val))
    intro i
    change (a i.val).block [1] = (a i.val).block (resultRows (a i.val))
    simp only [resultRows,i.property]
  let f := @Subtype.val α (fun i => ¬Models.scan (a i).rows = none)
  have ex (i) : ∃ y, Models.scan (a (f i)).rows = some y :=
    Option.ne_none_iff_exists'.mp i.property
  choose y e using ex
  have d := w.reindex f
  have p := parse (b := fun i => (y i).1.val) (chosen_parameter (y := y) d e)
  have q := chosen_family (y := y) d e
  apply Word.congr (modelImages (j := fun i => (y i).1) d p (fun i => (y i).2) q)
  intro i
  change (a (f i)).block (trialList _ (y i)) = (a (f i)).block (resultRows _)
  simp only [resultRows,e i]

theorem quotientAt (w : Ready Γ a) {l : ∀ i, List (a i).G} (v : Items Γ a l)
    (j k : ∀ i, Fin (l i).length)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Mark Γ a (fun i => ((l i).get (j i))⁻¹ * (l i).get (k i)) := by
  have e := Scan.Table.mul (Scan.Table.inv (v.get w j hj) w.size) (v.get w k hk) w.size
  apply Word.congr e
  intro i
  simp only [map_mul,map_inv]

end GI.LogSquared.Wide.Wire.MatchPlay
end
