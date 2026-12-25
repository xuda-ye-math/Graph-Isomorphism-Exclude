module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairTrial

@[expose] public section

/-! # Read the actual pairing from the first successful trial -/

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


def scanPair (d : Deck) : ℕ → ℕ → Prop :=
  match Models.scan d.rows with
  | none => fun _ _ => False
  | some y => trialPair y.1 y.2

theorem pairOfScan (w : Ready Γ a) {b c : α → ℕ} (hb : Num Γ b) (hc : Num Γ c)
    : Num Γ (fun i => bit (scanPair (a i) (b i) (c i))) := by
  apply cases_word (empty_scan w)
  · apply Num.congr (Num.const _ (bit False))
    intro i
    simp only [scanPair,i.property]
  let f := @Subtype.val α (fun i => ¬Models.scan (a i).rows = none)
  have ex (i) : ∃ y, Models.scan (a (f i)).rows = some y :=
    Option.ne_none_iff_exists'.mp i.property
  choose y e using ex
  have d := w.reindex f
  have p := parse (b := fun i => (y i).1.val) (chosen_parameter (y := y) d e)
  have q := chosen_family (y := y) d e
  apply Num.congr (trialPairRead (j := fun i => (y i).1) d p (fun i => (y i).2) q
    (hb.reindex f) (hc.reindex f))
  intro i
  change _ = bit (scanPair (a (f i)) _ _)
  simp only [scanPair,e i]
  rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
