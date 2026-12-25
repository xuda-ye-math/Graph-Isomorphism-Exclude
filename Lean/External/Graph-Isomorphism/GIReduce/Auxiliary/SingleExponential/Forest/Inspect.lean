module

public import GIReduce.Auxiliary.SingleExponential.Forest.OutputOrder
public import GIReduce.Auxiliary.SingleExponential.Forest.Bisect
public import GIReduce.Auxiliary.SingleExponential.Forest.Pointwise

@[expose] public section

/-!
# One inspection of a retained forest

Complete the free refinements before charging any index. The first
failed local, width, size or generation test supplies a proper split.
When all tests pass, return the two ordered families of domains.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Recursion
open scoped Classical

variable {q : Instance} {x : Frame history q}

abbrev Outcome (x : Frame history q) := Split x ⊕ Displayed x

namespace Inspect

variable (R : Crown x) (hn : group x ≠ ⊥)

def fibers (ht : ∀ u, R.Thin u) (hs : ∀ u, Small R u) : Outcome x :=
  let p := fun u => Narrow.Full R u ht
  if h : failures x p ≠ [] then .inl (Narrow.cut R _ ht (failed x p h))
  else .inr (Output.result (x := x) ⟨R,ht,hs,passed x p (not_not.mp h)⟩ hn)

def areas (ht : ∀ u, R.Thin u) : Outcome x :=
  if h : failures x (Small R) ≠ [] then .inl (Half.cut _ R (failed x (Small R) h))
  else fibers R hn ht (passed x (Small R) (not_not.mp h))

def widths : Outcome x :=
  if h : failures x R.Thin ≠ [] then .inl (broad R _ (failed x R.Thin h))
  else areas R hn (passed x R.Thin (not_not.mp h))

variable (x)

def localActions (hp : Local.Prim x) : Outcome x :=
  if hn : group x = ⊥ then .inr (.trivial (Displayed.subsingleton hn))
  else if h : Local.faults x ≠ [] then .inl (Local.cut x _ hp (Local.first x h))
  else widths (x := x) ⟨valid x,Local.reduced x (not_not.mp h)⟩ hn

def restore (b : Split (Refine.frame x)) : Split x where
  L := b.L
  proper := b.proper
  forest := b.forest
  valid := b.valid
  charge := b.charge.trans (Nat.pow_le_pow_right (by decide)
    (Refine.free x (2 * q.degree)).toRefines.mono)
  test := b.test
  mem := b.mem

def display : Displayed (Refine.frame x) → Displayed x
  | .trivial h => .trivial h
  | .product hp k a hs b hl hu => .product hp k ⟨a.D,a.series⟩ hs ⟨b.D,b.series⟩ hl hu

end Inspect

def inspect (x : Frame history q) : Outcome x :=
  (Inspect.localActions (Refine.frame x) (Local.refined x)).map
    (Inspect.restore x) (Inspect.display x)

end GI.Auxiliary.SingleExponential.Forest
