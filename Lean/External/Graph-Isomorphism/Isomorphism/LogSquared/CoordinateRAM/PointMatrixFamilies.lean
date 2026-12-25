module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixOrder

@[expose] public section

/-! # Pass fixed-vector queries to the four uniform matrix presentations -/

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


abbrev atMatrix {p : Format} {k : ℕ} {d : Presentation} (r : RepresentationOf p k d) :=
  atPair p k d r

def trialTest {n : ℕ} (z : Trial n) : Family z → ℕ → ℕ → Bool → Prop
  | .sl => atMatrix (specialMap (Format.ofTrial z) z.val.m)
  | .sp => atMatrix (symplecticMap (Format.ofTrial z) (z.val.m/2))
  | .su => atMatrix (unitaryMap (Format.ofTrial z) z.val.m (z.val.p^(z.val.a/2)))
  | .quad A => atMatrix (omegaMap (Format.ofTrial z) A)

set_option maxHeartbeats 600000 in
theorem trialRead (w : Ready Γ a) (g : Given Γ (fun i => (j i).val))
    (t : ∀ i, Family (j i))
    (h : Word Γ (fun i => (Format.ofTrial (j i)).marker (t i)))
    {b c : α → ℕ} (hb : Num Γ b) (hc : Num Γ c) (dual : Bool) :
    Num Γ (fun i => bit (trialTest (j i) (t i) (b i) (c i) dual)) := by
  let fmt := fun i => Format.ofTrial (j i)
  let m := fun i => (j i).val.m
  have s := space w.rows.count j g
  have ht := grid_payload (u := fmt) (m := m) (t := t) s h
  have pos := fun i => dimension (j i)
  apply tag_cases (u := fmt) (m := m) (t := t) h
    (fun i z => ones (bit (trialTest (j i) z (b i) (c i) dual)))
  · exact (s.specialTable pos).fixedAt hb hc dual
  · exact (trial_symplectic (j := j) w g).fixedAt hb hc dual
  · exact (trial_unitary w.rows.count j g).fixedAt hb hc dual
  · exact (ht.orthogonal s pos).fixedAt hb hc dual

end GI.LogSquared.Wide.Wire.MatchPlay
end
