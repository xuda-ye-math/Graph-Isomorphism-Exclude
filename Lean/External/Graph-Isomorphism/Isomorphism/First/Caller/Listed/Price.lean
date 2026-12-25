module

public import Isomorphism.First.Caller.Listed.Reset

@[expose] public section

/-!
# Polynomial cost of one trial

The cell stack has at most one compact record per row. The cost
includes decoding that whole stack, initializing a new accumulator,
all intersections and buffering the final optional answer.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.ListedBlock

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k d : ℕ} {r : Rates} (S : Seed) (B : Orbits.Meet deg k r)
    {w : Graph.Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}

def trialFactor := S.A (Orbits.bankStart deg+30) + B.A + 140
def trialPower := max S.b (max 7 B.b + 1)
def trialFee (N : ℕ) := trialFactor S B * N^trialPower S B

theorem bundle_size {N : ℕ} (hn : (Orbits.bits w h hf).length+2 ≤ N)
    (zs : List (Tables.Answer w.baseGroup)) (hc : ∀ z ∈ zs, Compact w.p z) :
    (bundle (w.firstBase h hf) zs).length ≤ (2*N^7+1) * zs.length := by
  induction zs with
  | nil => rw [List.length_nil,Nat.mul_zero]; exact le_rfl
  | cons z zs ih =>
    rw [List.forall_mem_cons] at hc
    have h₁ := ih hc.2
    have h₂ := Orbits.wire_size hn z hc.1
    rw [bundle_cons,List.length_append,Driver.frame_length,List.length_cons,Nat.mul_succ]
    change _ + (2*(Orbits.wire w h hf z).length + 1) ≤ _
    omega

theorem trial_price {N t m x y : ℕ} (ht : t+2 ≤ N) (hm : m ≤ N)
    (hx : x ≤ (2*N^7+1)*m) (hy : y ≤ N^7) :
    1+(1+(1+(16*x+7)+seedFee S deg t)+(unitCost B N*m+1))+(5*y+1) ≤ trialFee S B N := by
  have hN : 0 < N := by omega
  have he : 8 ≤ trialPower S B := by unfold trialPower; omega
  have ht' := Orbits.scale (A := S.A (Orbits.bankStart deg+30)) ht hN
    (show S.b ≤ trialPower S B from le_max_left ..)
  have hy' := hy.trans (Nat.pow_le_pow_right hN (by omega : 7 ≤ trialPower S B))
  have hu := Nat.le_self_pow (by omega : trialPower S B ≠ 0) N
  have hx' := hx.trans (Nat.mul_le_mul_left _ hm)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,← pow_succ,show 7+1 = 8 from rfl] at hx'
  have hv := Nat.pow_le_pow_right hN he
  have hc := Nat.mul_le_mul_left (unitCost B N) hm
  unfold unitCost at hc
  rw [Nat.mul_assoc (B.A+40) _ N,← pow_succ] at hc
  have hq := hc.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hN (show max 7 B.b + 1 ≤ trialPower S B from le_max_right ..)))
  rw [Nat.add_mul B.A 40 (N^trialPower S B)] at hq
  rw [trialFee,trialFactor,Nat.add_mul,Nat.add_mul,seedFee,unitCost]
  omega

end GI.Graph.FirstPlans.Frame.Layers.ListedBlock
