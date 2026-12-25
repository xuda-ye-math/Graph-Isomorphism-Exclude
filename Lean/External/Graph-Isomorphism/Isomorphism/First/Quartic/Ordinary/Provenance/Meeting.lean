module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.Ordinary.Provenance.Algebra

@[expose] public section

/-!
# The only recursive address of an aligned meeting

The local tests and decoding steps do not issue a child. A meeting
that leaves the current kernel uses the frame of the prescribed cut.
That frame has pointwise kernel lifts for every pair of cosets.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d a e : ℕ} {j u v : Internal d} {F : Frame j} {H : Frame u} {R : Frame v}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun q : R.Request c => q.val.Reply) y)
    (x : F.RowSource) (C : (x.presented true).Common)
    (T : C.presented.Cuts) (A B : GeneratorCoset C.group)
    (ord : ExceptionalOrder.{0} d a)
    (models : GI.CFSG.Factors) (h : x.Contains true)
    (hp : T.Cheap F.taskPotential) (entry : H.Entry F)
    (scope : R.Raised F p e) (grant : Raised.Grant a p e r c v)
    (hd : 5 ≤ d) (send : H.Sends D y a) (fee : ℕ) (f : R.ShortAnswers c)
    {I : D.Child y → Prop} (valid : send.Preserves I)

include valid

theorem meeting_call_honors :
    (x.meeting_call go C T A B ord models h hp entry scope grant hd send).Honors f I := by
  unfold meeting_call
  apply Branch.Fragment.Honors.adapt
  apply Branch.Fragment.Honors.price
  unfold Raised.route
  split
  · exact fun _ hy => (List.not_mem_nil hy).elim
  · rename_i hn
    intro w hw
    let e := x.meeting_edge C T A B ord models h hp entry ((T.frame A B).unfinished_mass hd hn)
    change w ∈ [(send (T.frame A B) e).child] at hw
    rw [List.mem_singleton] at hw
    exact hw ▸ valid (T.frame A B) e (T.pointwise A B)

theorem meeting_honors :
    (x.meeting go C T A B ord models h hp entry scope grant hd send fee).Honors f I := by
  unfold meeting
  apply Branch.Fragment.Honors.finish
  exact x.meeting_call_honors go C T A B ord models h hp entry scope grant hd send f valid

variable (outer : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (L : (x.presented true).Side) (hl : x.Aligned true L) (hi : C.Inside L)

theorem aligned_call_honors :
    (x.aligned_call go models outer h L hl C hi A B ord entry scope grant hd send fee).Honors f I :=
  x.meeting_honors go C (x.commonCuts models outer h L hl C) A B ord models h
    (x.common_cheap models outer h L hl C hi) entry scope grant hd send fee f valid

end GI.Faithful.Ordinary.Frame.RowSource
