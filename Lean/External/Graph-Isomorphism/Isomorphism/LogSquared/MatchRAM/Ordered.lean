module

public import Isomorphism.LogSquared.MatchRAM.Field
public import GITheory.LogSquared.Models.Scan

@[expose] public section

/-! # The parameter index of the first successful family -/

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

def hit (d : Deck) (z : Trial d.rows.length) := (selected d z).isSome

def fields (d : Deck) := (parameters d.rows.length).attach

theorem first_parameter (d : Deck) :
    (fields d).find? (hit d) = (Models.scan d.rows).map Sigma.fst := by
  unfold fields Models.scan
  generalize (parameters d.rows.length).attach = l
  induction l with
  | nil => rfl
  | cons z l ih =>
    cases e : selected d z with
    | none =>
      simp only [List.find?_cons,hit,e,List.findSome?,Models.attempt,← selected_eq]
      exact ih
    | some t =>
      simp only [List.find?_cons,hit,e,List.findSome?,Models.attempt,← selected_eq]
      rfl

set_option maxHeartbeats 500000 in
theorem field_tests (w : Ready Γ a) :
    Num (Γ.bindFin fun i => (fields (a i)).length)
      (fun z => bit (hit (a z.1) ((fields (a z.1)).get z.2) = true)) := by
  let n := fun i => (fields (a i)).length
  let z := fun x : Σ i, Fin (n i) => (fields (a x.1)).get x.2
  have g := parse (Γ := Γ.bindFin n) (b := fun x => (z x).val)
    (ModelPlay.trials w.rows.count).entries
  have h := no_family (Γ := Γ.bindFin n) (a := fun x => a x.1) (j := z) (w.lift n) g
  apply (bit_not h).congr
  intro i
  simp only [hit,z,Option.isSome_iff_ne_none]

theorem empty_scan (w : Ready Γ a) :
    Num Γ (fun i => bit (Models.scan (a i).rows = none)) := by
  apply (find_none (l := fun i => fields (a i)) (q := fun i => hit (a i))
    (ModelPlay.trials w.rows.count).count (field_tests w)).congr
  intro i
  rw [first_parameter,Option.map_eq_none_iff]

end GI.LogSquared.Wide.Wire.MatchPlay
end
