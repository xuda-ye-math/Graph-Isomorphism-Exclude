module

public import Isomorphism.First.Caller.Listed.Price
public import GIMachine.First.Stage.Price

@[expose] public section

/-!
# A uniform bound for one conjunction stack

Include the length of the stack in the size parameter. Each actual
raw request is charged using its uncompressed volume, with repeated
occurrences accounted for separately.
-/

namespace GI.Quartic.Table.Intersections

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.Tables

def allowance (e n : ℕ) := n + (n+1) * n ^ (15+e) + n * (n^13)^5

theorem allowance_poly (e : ℕ) : Poly (allowance e) :=
  (Poly.input.add ((Poly.input.add (Poly.const 1)).mul (First.Stage.power Poly.input _))).add
    (Poly.input.mul (First.Stage.power (First.Stage.power Poly.input _) _))

variable {d N : ℕ} {w : Graph.Payload} {h : GammaHat d w.baseGroup} {hf : w.FaithfulFirst}
    {r : Rates} (f : w.FirstReplies h hf r) (hd : 1 ≤ d) (l : List (Answer w.baseGroup))

theorem price (hc : ∀ z ∈ l, Compact w.p z)
    (hb : (Orbits.bits w h hf).length + 2 + d ≤ N)
    (hn : (w.firstTable h hf).measure (w.firstBase h hf) ≤ N) (hl : l.length ≤ N) :
    Orbits.cost w h hf f
      (Listed.conjunction (w.firstBase h hf) r (w.firstTable h hf) hd l) ≤
      allowance r.operation N := by
  let R := w.firstBase h hf
  let t := w.firstTable h hf
  let D := Listed.conjunction R r t hd l
  have hp := Listed.conjunction_within R r t hd f l hc
  have hv (q : w.FirstTask h hf r) (hq : q ∈ D.requests f) :
      Resolve.volume w h hf q ≤ (N^13)^5 := by
    apply (q.val.problem.volume_le (addAuxiliary R q.val.extra)).trans
    apply (q.val.problem.units_bound (addAuxiliary R q.val.extra)).trans
    exact Nat.pow_le_pow_left ((hp.2.2 q hq).trans (Nat.pow_le_pow_left hn _)) 5
  have hw := hp.1.trans (Nat.mul_le_mul (Nat.add_le_add_right hl 1) (Nat.pow_le_pow_left hn _))
  exact Nat.add_le_add (Nat.add_le_add hb hw) ((Query.map_sum_le (D.requests f)
    (Resolve.volume w h hf) _ hv).trans (Nat.mul_le_mul_right _ (hp.2.1.trans hl)))

end GI.Quartic.Table.Intersections
