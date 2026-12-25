module

public import Isomorphism.LogSquared.ReplayRAM.Large
public import Isomorphism.LogSquared.ReplayRAM.Trace

@[expose] public section

/-! # Translate proposals into direct or recursive events -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Source

variable (A : Source) {k : ℕ}

variable (v : Visit)

def direct (y : Faithful.Input v.d) : Event :=
  ⟨true,false :: y.payload.encode,y.encodeReply (A.base.answer y)⟩

def call (y : Faithful.Input v.d) : Event :=
  if y.degree^4 ≤ v.j.degree^3 then
    ⟨false,y.payload.encode,y.encodeReply (A.fixed.answers v.d v.hd y)⟩
  else A.direct v y

def dispatch (y : A.Offer v) : Event := A.call v y.val

theorem word (h : A.Active v) (y : A.Offer v) (hy : y ∈ A.offers v h) :
    (A.dispatch v y).r = y.val.encodeReply (A.response v y) := by
  unfold dispatch call
  split
  · rfl
  · rename_i hno
    unfold response
    rw [A.short_answer v.hd y.val (A.short v h y hy hno)]
    rfl

theorem filter (hs : 1 < v.j.degree) (l : List (A.Offer v)) :
    Event.calls (l.map (A.dispatch v)) =
      (l.flatMap fun y => (handle A.base v.j hs y).requests (A.fixed.replies v)).map
        (pairAt (A.fixed.replies v)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,List.flatMap_cons,List.map_append,← ih,dispatch,call,handle]
    split <;> rfl

theorem history (h : A.Active v) :
    Event.calls ((A.offers v h).map (A.dispatch v)) = (A.fixed.deck v).log := by
  change _ = tapeOf ((A.fixed.driver v.d v.hd).step v.j) _
  rw [A.enter v.hd v.j h,tapeOf,Query.requests_substitute,(A.agreement v h).2]
  exact A.filter v h.size _

theorem output (h : A.Active v) : (A.fixed.deck v).answer =
    v.j.encodeReply ((A.plan v h).run (A.response v)) := by
  change v.j.encodeReply (((A.fixed.driver v.d v.hd).step v.j).run _) = _
  rw [A.enter v.hd v.j h,Query.run_substitute,(A.agreement v h).1]
  rfl

end Source

end GI.LogSquared.Replay
end
