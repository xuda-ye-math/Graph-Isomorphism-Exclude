module

public import GIMachine.Quartic.Affine.Principal.Capacity
public import GIMachine.SingleExponential.Affine.Descent.Bounds
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIMachine.SingleExponential.Affine.Principal.Width
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# A polynomial bound for the entire traversal tape
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace Collect

open GI.Vector.Affine.Frame
open Descent

open GI.Tables

variable {a i b c : ℕ} (z : Leaf i)

theorem outcome_bound_singleExponential
    (hp : ∀ (K : z.M.NormalNode) (B : z.M.Packing K a (z.d+2+Nat.clog 2 z.N)),
      (packedCode z.u B).length ≤ z.singleExponentialCap ^ b)
    {K : z.M.NormalNode} (r : z.M.Outcome K a (z.d+2+Nat.clog 2 z.N)) :
    (outcome z.u r).length ≤ z.singleExponentialCap ^ (max (15*17) b + 1) := by
  have h := Nat.one_le_pow (max (15*17) b) z.singleExponentialCap ((by decide : 0 < 2).trans_le z.singleExponentialTwo)
  cases r with
  | packed B =>
    rw [outcome,List.length_cons]
    exact Size.add z.singleExponentialTwo (Size.up z.singleExponentialTwo (hp _ B) (le_max_right _ _)) h
  | restrict r =>
    rw [outcome,List.length_cons]
    exact Size.add z.singleExponentialTwo (Size.up z.singleExponentialTwo (restriction_bound_singleExponential z r.toRestriction)
      (le_max_left _ _)) h

private theorem port_bound_singleExponential {e f n : ℕ} {s y x : Bits} {t : Bool}
    (hn : 2 ≤ n) (hs : s.length ≤ n ^ e) (hy : y.length ≤ n ^ f)
    (hx : x.length ≤ n ^ 193) :
    (t :: port s y x).length ≤ n ^ (max (e+2) (max (f+2) 193 + 1) + 2) := by
  rw [List.length_cons,port,List.length_append,List.length_append]
  exact Size.add hn (Size.plus hn (frame_bound hn hs)
    (Size.plus hn (frame_bound hn hy) hx))
    (Nat.one_le_pow _ _ ((by decide : 0 < 2).trans_le hn))

theorem state_bound_singleExponential
    (ha : ∀ (K : z.M.NormalNode) (A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)),
      (advanceCode z.u A).length ≤ z.singleExponentialCap ^ c)
    (hp : ∀ (K : z.M.NormalNode) (B : z.M.Packing K a (z.d+2+Nat.clog 2 z.N)),
      (packedCode z.u B).length ≤ z.singleExponentialCap ^ b)
    (y : State z.M a (z.d+2+Nat.clog 2 z.N)) (hy : y.depth ≤ 2*z.M.dimension^2) :
    (y.word z.u z.input).length ≤ z.singleExponentialCap ^ power c b := by
  cases y with
  | @seek K s =>
    have hg := Size.up z.singleExponentialTwo (generator_bound_singleExponential z K) (by omega : 27 ≤ max (15*17) b + 1)
    exact port_bound_singleExponential (t := true) z.singleExponentialTwo (stack_bound_singleExponential z ha s hy) hg z.input_bound_singleExponential
  | back s r =>
    exact port_bound_singleExponential (t := false) z.singleExponentialTwo (stack_bound_singleExponential z ha s hy)
      (outcome_bound_singleExponential z hp r) z.input_bound_singleExponential

theorem tape_bound_singleExponential (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)
    (ha : ∀ (K : z.M.NormalNode) (A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)),
      (advanceCode z.u A).length ≤ z.singleExponentialCap ^ c)
    (hp : ∀ (K : z.M.NormalNode) (B : z.M.Packing K a (z.d+2+Nat.clog 2 z.N)),
      (packedCode z.u B).length ≤ z.singleExponentialCap ^ b)
    (j : ℕ) (hj : j ≤ 2*z.M.dimension^2) :
    (tape z H j).length ≤ z.singleExponentialCap ^ power c b :=
  state_bound_singleExponential z ha hp _ ((depth_bound (H z.d) z.hs z.hn _ j).trans hj)

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
