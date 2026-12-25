module

public import Isomorphism.Quartic.Graph.Visit
public import Isomorphism.First.Quartic.Radical.Prepare
public import Isomorphism.First.Caller.Primitive.Size
public import Isomorphism.First.Caller.Adjusted.Frame

@[expose] public section

/-!
# The precise remaining prepared-table calculation

The caller puts the unary request scale, degree, packet size, radical
description and adjusted table in register zero. The block returns the
numbered compact answer there. Its call log is the exact ordered log of
the prepared traversal, consisting entirely of ordinary pairs.
-/

namespace GI.Quartic.Table

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.Tables

structure PreparedBlock (deg k : ℕ) (r : Rates) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (callerRates r)),
    (∀ q : w.FirstTask h hf (callerRates r), q.val.Good w.p (f q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      ∀ s, (localPort (deg + 13)).prepared d s → s.reg (30 + deg) = Orbits.bits w h hf →
        s.reg (42 + deg) = (adjustInput x).reverse →
        LocalRun (Resolve.rawPort k w h hf f) code (s.set 0 (Layers.Quartic.prepared x r))
          (s.set 0 (AdjustedBlock.answer x ((visit r hd x).run f))) ((visit r hd x).requests f)
          (A * (Layers.Quartic.reserve x) ^ b)

namespace PreparedBlock

variable {d deg k : ℕ} {r : Rates} (hd : 5 ≤ d)
    {w : Graph.Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    (f : w.FirstReplies h hf (callerRates r))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)

def budget :=
  longCost 10 w h hf f ((primitive r d hd).expand (w.firstBase h hf) (w.firstTable h hf) x)
    (adjustInput x)

theorem positive : 0 < budget hd f x := by
  unfold budget longCost Orbits.cost
  omega

theorem reserve_bound (hx : x.Valid) :
    Layers.Quartic.reserve x ≤ (2 * 16 ^ 28) * (budget hd f x) ^ 28 := by
  let N := budget hd f x
  have h₁ : requestScale d + (Orbits.bits w h hf).length + d + 2 ≤ N := by
    have := visit_scale r hd x f
    unfold N budget longCost Orbits.cost
    omega
  have h₂ : Primitive.span (w.firstBase h hf) (w.firstTable h hf) ≤ 16 * N := by
    change 2 + d + (16 + (Orbits.bits w h hf).length) + _ ≤ _
    unfold N budget longCost Orbits.cost
    omega
  have h₃ := (Primitive.adjust_size x hx).trans (Nat.pow_le_pow_left h₂ 28)
  have h₄ : N ≤ (16 * N) ^ 28 := (Nat.le_mul_of_pos_left N (by decide : 0 < 16)).trans
    (Nat.le_self_pow (by decide) _)
  change requestScale d + (Orbits.bits w h hf).length + d + (adjustOutput x).length + 2 ≤
    2 * 16 ^ 28 * N ^ 28
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  omega

end PreparedBlock

end GI.Quartic.Table
