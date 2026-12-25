module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairDot
public import Isomorphism.LogSquared.MatchRAM.Split
public import Isomorphism.LogSquared.MatchRAM.Answer
public import Isomorphism.LogSquared.MatchRAM.Accept

@[expose] public section

/-! # Evaluate a pairing in the dimension of the recognized family -/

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

def trialPair {n : ℕ} (z : Trial n) : Family z → ℕ → ℕ → Prop
  | .sp => zeroTuple (Format.ofTrial z) (z.val.m / 2 + z.val.m / 2)
  | .sl | .su | .quad _ => zeroTuple (Format.ofTrial z) z.val.m

theorem trialPairRead (w : Ready Γ a) (g : Given Γ (fun i => (j i).val))
    (t : ∀ i, Family (j i))
    (h : Word Γ (fun i => (Format.ofTrial (j i)).marker (t i)))
    {b c : α → ℕ} (hb : Num Γ b) (hc : Num Γ c) :
    Num Γ (fun i => bit (trialPair (j i) (t i) (b i) (c i))) := by
  have u := (space w.rows.count j g).zeroAtRanks hb hc
  have v := (half_space (j := j) w g).zeroAtRanks hb hc
  exact tag_cases (u := fun i => Format.ofTrial (j i)) (m := fun i => (j i).val.m)
    (t := t) h (fun i z => ones (bit (trialPair (j i) z (b i) (c i)))) u v u u

end GI.LogSquared.Wide.Wire.MatchPlay
end
