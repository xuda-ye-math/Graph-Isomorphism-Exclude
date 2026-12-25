module

public import Isomorphism.LogSquared.CoordinateRAM.PointLawRead

@[expose] public section

/-! # Read the regular multiplication test for each of the four trial families -/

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

theorem presentationLaw {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)} (v : CoordinateTable Γ u m d r)
    (hb : Num Γ b) (hc : Num Γ c) (he : Num Γ e) :
    Num Γ (fun i => bit (law (d i).rows (b i) (c i) (e i))) :=
  readLaw (l := fun i => (d i).rows) (fun i => (d i).act)
    (fun i => (d i).faithful) v.permutations v.rows.count hb hc he

set_option maxHeartbeats 600000 in
theorem modelLaw (w : Ready Γ a) (g : Given Γ (fun i => (j i).val))
    (t : ∀ i, Family (j i))
    (h : Word Γ (fun i => (Format.ofTrial (j i)).marker (t i)))
    (hb : Num Γ b) (hc : Num Γ c) (he : Num Γ e) :
    Num Γ (fun i => bit (law (model (a i) (j i) (t i)).rows (b i) (c i) (e i))) := by
  let fmt := fun i => Format.ofTrial (j i)
  let m := fun i => (j i).val.m
  have s := space w.rows.count j g
  have ht := grid_payload (u := fmt) (m := m) (t := t) s h
  have pos := fun i => dimension (j i)
  apply tag_cases (u := fmt) (m := m) (t := t) h
    (fun i z => ones (bit (law (model (a i) (j i) z).rows (b i) (c i) (e i))))
  · exact presentationLaw (s.specialTable pos) hb hc he
  · exact presentationLaw (trial_symplectic (j := j) w g) hb hc he
  · exact presentationLaw (trial_unitary w.rows.count j g) hb hc he
  · exact presentationLaw (ht.orthogonal s pos) hb hc he


end GI.LogSquared.Wide.Wire.MatchPlay
end
