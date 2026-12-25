module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Dispatch
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Selector
public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Vector
public import Isomorphism.Quartic.Affine.Descent.Result

@[expose] public section

/-!
# The affine singleton program

The same semantic policy determines the ordered leaf result, the
operators on the lower recursive call, and the caller's final shifted
coset. The RAM cost of the entire descent uses one capacity parameter.
The request counter of the semantic policy is bounded separately.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.Quartic

variable {i k b : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)
    (hL : ∀ d, (L d).Priced b) (hp : LinearRoutine L) (hs : s.backend.routine)
    (tw : Nonunit.Twist)

def execute (k : ℕ) (hp : LinearRoutine L) (hs : s.backend.routine)
    (tw : Nonunit.Twist) : Solver k i (policy L s) :=
  solver _ (policy_selects L s tw) (policy_simple L s hp hs) k

def assembled (hL : ∀ d, (L d).Priced b) (hp : LinearRoutine L) (hs : s.backend.routine)
    (tw : Nonunit.Twist) :
    Linear.VectorLeaf k i (fun d => (policy L s d).solver) (policy_priced L s hL) :=
  vector (policy L s) (policy_priced L s hL) (execute L s (k+1) hp hs tw)

include hL hp hs tw in
theorem uniform :
    ∃ (p : Program) (A q : ℕ), ∀ (z : Valid i) (r : State),
      r.reg 26 = Codec.nat.put z.d → Clean k r →
      RunsTo p (r.set 0 z.input)
        (r.set 0 (z.output (policy L s) (policy_priced L s hL))) (A*z.cap^q) :=
  Valid.priced _ (policy_priced L s hL) (execute L s (k+1) hp hs tw)

end GI.RAM.QuarticProjection.Inflation.Affine
