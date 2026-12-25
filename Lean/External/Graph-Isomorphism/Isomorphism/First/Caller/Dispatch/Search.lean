module

public import Isomorphism.First.Caller.Dispatch.Long
public import GIMachine.First.Scan.Program

@[expose] public section

/-!
# The computed image-search branch

The cap is generated only for a long block. The price includes the
entire cap even on an early successful scan, as provided by the
explicit search reserve in the mathematical dialogue.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Long

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Cap GI.Tables

variable {deg k a : ℕ} {r : Rates} {M : Orbits.Services r a}
    (S : First.Scan.Routine) (L : ListedBlock deg k r) (B : ResidualBlock deg k M)

theorem price {N : ℕ} (hN : 0 < N) :
    1 + Host.ratio S a deg * (16*N)^Host.powerBound S a deg +
      branchFactor L B * N^branchExp L B ≤
      factor S L B * 16^exponent S L B * N^exponent S L B := by
  rw [Nat.mul_assoc,← Nat.mul_pow,factor,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have he : 0 < 16*N := by omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ he)
    (Orbits.scale le_rfl he (le_max_left _ _)))
    (Orbits.scale (by omega) he (le_max_right _ _))

def withScan (hm : ∀ d hd, (M d hd).Correct) : Long deg k M where
  code := program S a deg L.code B.code
  A := factor S L B * 16^exponent S L B
  b := exponent S L B
  run := by
    intro d hd w h hf f hv n m ρ σ p i c u hn hp hl hc hs R D raw s hr hw
    let N := longCost a w h hf f D raw
    have hN : 0 < N := by unfold N longCost Orbits.cost; omega
    have hw' : (host w h hf p i c u).width + 18 +
        limit (w.firstBase h hf) (w.firstTable h hf) a ≤ 16*N := by
      rw [host_width]
      change raw.length + d + (Orbits.bits w h hf).length + 1 + 18 + _ ≤ _
      unfold N longCost Orbits.cost
      omega
    have hscan := scan_run w h hf p i c u S a s hr hw hw'
    have hbranch := branch_run L B hd (hm d hd) w h hf f hv p i c u hn hp hl hc hs s hr
    exact (LocalRun.after hscan hbranch).mono (price S L B hN)

def build (hm : ∀ d hd, (M d hd).Correct) : Long deg k M :=
  withScan First.Scan.routine L B hm

theorem build_code (hm : ∀ d hd, (M d hd).Correct) :
    (build L B hm).code = program First.Scan.routine a deg L.code B.code := rfl

end GI.Graph.FirstPlans.Frame.Layers.Long
