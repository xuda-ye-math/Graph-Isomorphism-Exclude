module

public import GIReduce.Vector.Affine.Principal.Collect
public import GIMachine.Quartic.Affine.Principal.Layer

@[expose] public section

/-!
# The explicit stack for collecting permutation quotients

An advancing layer leaves its packet on the stack. A scalar kernel or
a strict restriction changes the direction of the traversal. Returning
through one stack frame prepends the quotient or passes a restriction
unchanged. A completed root state is stationary.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

namespace Collect

open GI.Vector.Affine.Frame

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : M.NormalNode}

inductive Trail (M : GI.Vector.Affine.Frame.{0,0,0} p P d) (a R : ℕ) :
    M.NormalNode → Type 1
  | empty : Trail M a R M.initial
  | push {K : M.NormalNode} (s : Trail M a R K) (A : M.Advance K a R) :
      Trail M a R A.next

inductive State (M : GI.Vector.Affine.Frame.{0,0,0} p P d) (a R : ℕ) : Type 1
  | seek {K : M.NormalNode} (s : Trail M a R K)
  | back {K : M.NormalNode} (s : Trail M a R K) (b : M.Outcome K a R)

def State.start (M : GI.Vector.Affine.Frame.{0,0,0} p P d) (a R : ℕ) :
    State M a R := .seek .empty

def lift (hs : M.action.Simple) (hn : 0 < M.dimension) (A : M.Advance K a R) :
    M.Outcome A.next a R → M.Outcome K a R :=
  letI : Nontrivial M.V := M.dimension_pos_iff.mp hn
  fun
    | .packed b => .packed (Packing.prepend (M.commutant_field hs hn) hs A b)
    | .restrict r => .restrict r

def returnStep (hs : M.action.Simple) (hn : 0 < M.dimension) :
    {K : M.NormalNode} → (s : Trail M a R K) → M.Outcome K a R → State M a R
  | _, .empty, b => .back .empty b
  | _, .push s A, b => .back s (lift hs hn A b)

variable (H : GI.Simple.ExceptionalAut.{0} d a)
    (hs : M.action.Simple) (hn : 0 < M.dimension)

def accept (s : Trail M a R K) : M.LayerDecision K → State M a R :=
  letI : Nontrivial M.V := M.dimension_pos_iff.mp hn
  let he := M.commutant_field hs hn
  fun
    | .scalar h => .back s (.packed (Packing.finish he h))
    | .restrict r => .back s (.restrict r)
    | .abelian L => .seek (.push s (L.advance he))
    | .perfect L => .seek (.push s (L.advance he hs H))

def step : State M a R → State M a R
  | .seek (K := K) s => accept H hs hn s (findLayer K hs hn).answer
  | .back s b => returnStep hs hn s b

theorem fixed (b : M.Outcome M.initial a R) :
    step H hs hn (.back .empty b) = .back .empty b := rfl

end Collect
end GI.RAM.First.Quartic.Inflation.Affine.Principal
