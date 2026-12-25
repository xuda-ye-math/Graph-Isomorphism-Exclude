module

public import GIReduce.Bound.Height.Joined.Quartic.Expanded
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Pointwise

@[expose] public section

/-!
# Tracking children of a substituted fragment

The invariant is a property of the actual address, not of the
estimated count. Local tests can reject before any address is
issued. Finishing a fragment and changing its allowance leave the
issued addresses unchanged.
-/

noncomputable section

namespace GI.Tasks.Branch.Fragment

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe n i

variable {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    {go : D.Calls (fun q : R.Request c => q.val.Reply) y}
    {α β : Type} {mass firstWork firstCalls work calls eqns : ℕ}
    {good : α → Prop} {done : β → Prop} {guard : Prop}
    {f : R.ShortAnswers c} {I : D.Child y → Prop}

def Honors (P : Fragment go α good guard mass eqns work calls)
    (f : R.ShortAnswers c) (I : D.Child y → Prop) : Prop :=
  ∀ w ∈ P.visits f, I w

variable {P : Fragment go α good guard mass eqns work calls}

theorem Honors.price (h : P.Honors f I) {w q : ℕ} (hw : work ≤ w) (hc : calls ≤ q) :
    (P.price hw hc).Honors f I := h

theorem Honors.adapt (h : P.Honors f I) {mass' eqns' : ℕ} {guard' : Prop}
    (hg : guard' → guard) (hm : mass ≤ mass') (he : eqns ≤ eqns') :
    (P.adapt hg hm he).Honors f I := h

theorem Honors.finish (h : P.Honors f I)
    (recover : α → β) (fee : ℕ) (he : ∀ z, good z → done (recover z)) :
    (P.finish recover fee he).Honors f I := h

theorem Honors.charge (h : P.Honors f I) (fee : ℕ) :
    (P.charge fee).Honors f I := h

theorem honors_afterLocal (test : R.ShortProgram c α) (good : α → Prop)
    (ok : ∀ f, ValidShort f test → good (test.run f))
    (bound : ∀ f, test.localCost f ≤ firstWork ∧ (test.requests f).length ≤ firstCalls)
    (next : ∀ v : α, Fragment go β (fun w => good v → done w) True mass 0 work calls)
    (h : (next (test.run f)).Honors f I) :
    (afterLocal go test good ok bound next).Honors f I := h

end GI.Tasks.Branch.Fragment

namespace GI.Faithful.Ordinary.Frame

open GI.Tasks GI.RAM

universe n i

variable {d a : ℕ} {j : Internal d} {H : Frame j}
    {D : Branch.{n,i,0}} {y : D.Node}

def Sends.Preserves (send : H.Sends D y a) (I : D.Child y → Prop) : Prop :=
  ∀ {v : Internal d} (G : Frame v) (e : H.OrdinaryEdge G a),
    FrameTable.Pointwise G → I (send G e).child

end GI.Faithful.Ordinary.Frame
