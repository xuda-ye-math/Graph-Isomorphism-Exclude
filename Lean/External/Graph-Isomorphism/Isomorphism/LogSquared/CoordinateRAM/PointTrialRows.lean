module

public import Isomorphism.LogSquared.CoordinateRAM.PointDecoder

@[expose] public section

/-! # Identify the exact covering projections in each of the four families -/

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



open GI.LogSquared.Wide.Wire.CoordinatePlay.RowPoints

def trialList (d : Deck) (y : Answer d.rows.length) :=
  trialRows d (model d y.1 y.2)

theorem trialList_eq (d : Deck) (y : Answer d.rows.length) (h : Models.Ready d.all y) :
    trialList d y = images h.readCover := by
  rcases y with ⟨v,t⟩
  unfold trialList trialRows
  cases t <;> rw [fromTrial_eq _ _ h.2.1.1] <;> rfl

set_option maxHeartbeats 600000 in
theorem modelImages (w : Ready Γ a) (g : Given Γ (fun i => (j i).val))
    (t : ∀ i, Family (j i))
    (h : Word Γ (fun i => (Format.ofTrial (j i)).marker (t i))) :
    Items Γ a (fun i => trialRows (a i) (model (a i) (j i) (t i))) := by
  let b := fun i => Format.ofTrial (j i)
  let m := fun i => (j i).val.m
  have s := space w.rows.count j g
  have ht := grid_payload (u := b) (m := m) (t := t) s h
  have pos := fun i => dimension (j i)
  apply tag_cases (u := b) (m := m) (t := t) h
    (fun i z => (a i).block (trialRows (a i) (model (a i) (j i) z)))
  · exact trialImages w (s.specialTable pos)
  · exact trialImages w (trial_symplectic (j := j) w g)
  · exact trialImages w (trial_unitary w.rows.count j g)
  · exact trialImages w (ht.orthogonal s pos)

end GI.LogSquared.Wide.Wire.MatchPlay
end
