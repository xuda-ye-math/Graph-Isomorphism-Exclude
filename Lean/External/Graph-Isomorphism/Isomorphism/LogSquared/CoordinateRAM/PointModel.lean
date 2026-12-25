module

public import Isomorphism.LogSquared.MatchRAM.Scan

@[expose] public section

/-! # Read the order of the selected covering group from the trial data -/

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


set_option maxHeartbeats 600000 in
theorem modelSize (w : Ready Γ a) (g : Given Γ (fun i => (j i).val))
    (t : ∀ i, Family (j i))
    (h : Word Γ (fun i => (Format.ofTrial (j i)).marker (t i))) :
    Num Γ (fun i => (model (a i) (j i) (t i)).n) := by
  let b := fun i => Format.ofTrial (j i)
  let m := fun i => (j i).val.m
  have s := space w.rows.count j g
  have ht := grid_payload (u := b) (m := m) (t := t) s h
  have pos := fun i => dimension (j i)
  apply tag_cases (u := b) (m := m) (t := t) h
    (fun i z => ones (model (a i) (j i) z).n)
  · exact (s.specialTable pos).rows.count
  · exact (trial_symplectic (j := j) w g).rows.count
  · exact (trial_unitary w.rows.count j g).rows.count
  · exact (ht.orthogonal s pos).rows.count

end GI.LogSquared.Wide.Wire.MatchPlay
end
