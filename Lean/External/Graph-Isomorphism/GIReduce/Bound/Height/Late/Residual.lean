module

public import GIReduce.Bound.Height.Late.Supplier

@[expose] public section

/-!
# Filling the regular part of a mixed controller

The common comparison and the active equations have different
input conditions. They share the residual budget. An active
equation can depend on the exact address of its entry in the
direct or duplicate frame.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Raised.Late

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d k : ℕ} {j u v : Internal d} {R : Frame j} {F : Frame u} {H : Frame v}
    {t : Plan} {hd : 5 ≤ d} {ht : F.Exact}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun z : R.Request t.rules => z.val.Reply) y)
    (S : t.Services hd k) (table : Rules)

structure Active (F : Frame u) (hd : 5 ≤ d) (k : ℕ) where
  direct : ∀ q : F.Equation hd k, Branch.Fragment go q.Reply q.Good q.Inside
    0 q.mass (work t.other j) (calls t.other j)
  duplicate : ∀ z (q : (F.originalFrame z).Equation hd k),
    Branch.Fragment go q.Reply q.Good q.Inside
      0 q.mass (work t.other j) (calls t.other j)

variable {go S table}

def residual (h : Available t table j) (scope : R.Raised F t.domain t.depth)
    (send : F.Sends D y t.a) (P : Supplier go S table F) (A : Active go F hd k) :
    Plan.Services.Residual go F ht hd k where
  late w := direct h scope send P w
  lateCopy z w := duplicate h scope send P z w
  active := A.direct
  activeCopy := A.duplicate

end GI.Faithful.Ordinary.Frame.Raised.Late
