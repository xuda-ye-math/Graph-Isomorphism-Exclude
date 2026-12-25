module

public import Isomorphism.LogSquared.MatchRAM.Scan

@[expose] public section

/-! # Read the weight of the selected natural module from the trial parameters -/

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



def scanWeight (d : Deck) : ℕ :=
  match Models.scan d.rows with
  | none => 1
  | some y => y.1.val.m * Nat.clog 2 (y.1.val.p ^ y.1.val.a)

theorem weightOfScan (w : Ready Γ a) : Num Γ (fun i => scanWeight (a i)) := by
  apply cases_word (empty_scan w)
  · apply Num.congr (Num.const _ 1)
    intro i
    simp only [scanWeight,i.property]
  let f := @Subtype.val α (fun i => ¬Models.scan (a i).rows = none)
  have ex (i) : ∃ y, Models.scan (a (f i)).rows = some y :=
    Option.ne_none_iff_exists'.mp i.property
  choose y e using ex
  have d := w.reindex f
  have p := parse (b := fun i => (y i).1.val) (chosen_parameter (y := y) d e)
  let j := fun i => (y i).1
  have t := space d.rows.count j p
  have n : Num (Γ.reindex f) (fun i => (j i).val.p ^ (j i).val.a) :=
    t.field.table.count.congr fun i => (Format.ofTrial (j i)).size_eq
  apply Num.congr (p.dim.mul (Cap.log_num n))
  intro i
  change _ = scanWeight (a (f i))
  simp only [scanWeight,e i,j]

end GI.LogSquared.Wide.Wire.MatchPlay
end
