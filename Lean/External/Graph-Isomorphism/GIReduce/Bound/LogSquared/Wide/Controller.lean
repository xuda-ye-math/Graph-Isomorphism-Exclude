module

public import GIReduce.Bound.LogSquared.Wide.Network

@[expose] public section

/-!
# From the residual services to the full frame dialogue

Use the mixed program only at the end of the inexpensive tests.
The rank estimate multiplies the call count but never the degree
of a packet. This is still a dialogue with local costs.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}


open Track
variable {main : GI.CFSG} {hd : 5 ≤ d} {e p : ℕ}

abbrev Networks (main : GI.CFSG) (hd : 5 ≤ d) (c : Rules) (w u e a b m : ℕ) :=
  ∀ (j : Internal d) (F : Frame j), F.Exact → 0 < F.taskMass → Stair.Hard F hd c →
    Network.{i} F main hd c w u e a b m

namespace Networks
variable (S : Networks.{i} main hd c w u e a b m)

def build : Tree.Build c w u hd := fun j F he hm hr => (S j F he hm hr).tree he hm

theorem correct : (Tree.resume S.build).Correct :=
  Tree.resume_correct S.build (fun j F he hm hr => (S j F he hm hr).correct he hm)

theorem priced :
    (Tree.resume S.build).Priced (Cost.coefficient e a b)
      (HeightScale.visitExponent + Cost.coefficient e a b)
      (Tree.calls (6 * Cost.requests e m)) u :=
  Tree.resume_priced S.build main
    (fun j F he hm hr => (S j F he hm hr).balanced he hm)
    (fun j hj F he hm hr => (S j F he hm hr).priced he hm hj)

variable (hc : c.prices.bits = Origin.bits w p) (hp : packetExponent ≤ (p+2)*42) (t : ℕ)

def compile : Solver c d w :=
  ((Tree.resume S.build).compile hc hp t).compile hc t

theorem valid : Correct (S.compile hc hp t) :=
  Origin.Continuation.correct _ hc t (Stair.Continuation.correct _ hc hp t S.correct)

theorem price :
    Priced (S.compile hc hp t)
      (0+((w+2)*t+(t+Cost.coefficient e a b)))
      (t+((p+2)*t+(Stair.price t+(HeightScale.visitExponent+Cost.coefficient e a b)+1))+1)
      (Tree.calls (6*Cost.requests e m)) (max (Origin.Action.exponent w p) (max Stair.exponent u)) :=
  Origin.Continuation.priced _ hc t (Stair.Continuation.priced _ hc hp t S.priced)

end Networks
end GI.LogSquared.Wide
end
