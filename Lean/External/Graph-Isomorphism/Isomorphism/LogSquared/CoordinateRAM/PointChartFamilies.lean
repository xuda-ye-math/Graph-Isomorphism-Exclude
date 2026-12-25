module

public import Isomorphism.LogSquared.CoordinateRAM.PointChartOrder

@[expose] public section

/-! # Pass local vector operations to the four uniform matrix presentations -/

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


abbrev atOperations {p : Format} {k : ℕ} {d : Presentation} (r : RepresentationOf p k d) :=
  atFour p k d r

def trialOps {n : ℕ} (z : Trial n) : Family z → Operations
  | .sl => atOperations (specialMap (Format.ofTrial z) z.val.m)
  | .sp => atOperations (symplecticMap (Format.ofTrial z) (z.val.m/2))
  | .su => atOperations (unitaryMap (Format.ofTrial z) z.val.m (z.val.p^(z.val.a/2)))
  | .quad A => atOperations (omegaMap (Format.ofTrial z) A)

set_option maxHeartbeats 600000 in
theorem trialOpsRead (w : Ready Γ a) (g : Given Γ (fun i => (j i).val))
    (t : ∀ i, Family (j i))
    (h : Word Γ (fun i => (Format.ofTrial (j i)).marker (t i)))
    {b c x y : α → ℕ} (hb : Num Γ b) (hc : Num Γ c) (hx : Num Γ x) (hy : Num Γ y)
    (op : Question) :
    Num Γ (fun i => bit (trialOps (j i) (t i) (b i) (c i) (x i) (y i) op)) := by
  let fmt := fun i => Format.ofTrial (j i)
  let m := fun i => (j i).val.m
  have s := space w.rows.count j g
  have ht := grid_payload (u := fmt) (m := m) (t := t) s h
  have pos := fun i => dimension (j i)
  apply tag_cases (u := fmt) (m := m) (t := t) h
    (fun i z => ones (bit (trialOps (j i) z (b i) (c i) (x i) (y i) op)))
  · exact (s.specialTable pos).opAt hb hc hx hy op
  · exact (trial_symplectic (j := j) w g).opAt hb hc hx hy op
  · exact (trial_unitary w.rows.count j g).opAt hb hc hx hy op
  · exact (ht.orthogonal s pos).opAt hb hc hx hy op

end GI.LogSquared.Wide.Wire.MatchPlay
end
