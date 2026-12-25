module

public import GIMachine.Quartic.Affine.Principal.Stationary
public import GIMachine.Quartic.Affine.Advance.Code

@[expose] public section

/-!
# The word stored during a layer traversal

The stack is a sequence of framed advance packets. Each packet
contains the generators of its next node. The current node therefore
needs explicit generators only in the forward direction. The original
input is a common suffix throughout the traversal.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

namespace Collect

open GI.Vector.Affine.Frame

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : M.NormalNode}

variable {m : ℕ} (u : M.G →* Perm m)

def outcome : M.Outcome K a R → Bits
  | .restrict r => false :: record u r.toRestriction
  | .packed b => true :: packedCode u b

def Trail.word : {K : M.NormalNode} → Trail M a R K → Bits
  | _, .empty => [false]
  | _, .push s A => true :: (Driver.frame (advanceCode u A) ++ s.word)

def State.word (x : Bits) : State M a R → Bits
  | .seek (K := K) s =>
    true :: (Driver.frame (s.word u) ++ (Driver.frame (gens u K) ++ x))
  | .back s b =>
    false :: (Driver.frame (s.word u) ++ (Driver.frame (outcome u b) ++ x))

def Trail.depth : {K : M.NormalNode} → Trail M a R K → ℕ
  | _, .empty => 0
  | _, .push s _ => s.depth+1

def State.depth : State M a R → ℕ
  | .seek s => s.depth
  | .back s _ => s.depth

theorem seek_depth (H : GI.Simple.ExceptionalAut.{0} d a)
    (hs : M.action.Simple) (hn : 0 < M.dimension)
    (s : Trail M a R K) (l : M.LayerDecision K) :
    (accept H hs hn s l).depth ≤ s.depth + 1 := by
  cases l
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact le_rfl
  · exact le_rfl

theorem step_depth (H : GI.Simple.ExceptionalAut.{0} d a)
    (hs : M.action.Simple) (hn : 0 < M.dimension)
    (y : State M a R) :
    (step H hs hn y).depth ≤ y.depth + 1 := by
  cases y with
  | seek s => exact seek_depth H hs hn s _
  | back s b =>
    cases s with
    | empty => exact Nat.le_succ _
    | push s A => exact (Nat.le_succ _).trans (Nat.le_succ _)

theorem depth_bound (H : GI.Simple.ExceptionalAut.{0} d a)
    (hs : M.action.Simple) (hn : 0 < M.dimension) (R j : ℕ) :
    ((step H hs hn)^[j] (State.start M a R)).depth ≤ j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (step_depth H hs hn _).trans (Nat.succ_le_succ ih)

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
