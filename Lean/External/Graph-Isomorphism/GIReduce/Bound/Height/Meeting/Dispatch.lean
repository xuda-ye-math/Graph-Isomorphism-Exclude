module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Meeting.Finish

@[expose] public section

/-!
# Executing the common callback with a raised top

One reached common call asks the root top oracle. An unreached
call has positive mass and follows the proved ordinary edge to
the next node of the mixed recursion. The result is pulled back
within the first input coset on the common group.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d a e : ℕ} {j u v : Internal d} {F : Frame j} {H : Frame u} {R : Frame v}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun z : R.Request c => z.val.Reply) y)

abbrev Sends (D : Branch.{n,i,0}) (y : D.Node) (H : Frame u) (a : ℕ) :=
  ∀ {v : Internal d} (G : Frame v), H.OrdinaryEdge G a →
    D.Port y v.Reply v.Good G.taskMass

namespace RowSource

variable (x : F.RowSource) (C : (x.presented true).Common)
    (T : C.presented.Cuts) (A B : GeneratorCoset C.group)
    (ord : ExceptionalOrder.{0} d a)

variable (models : GI.CFSG.Factors) (h : x.Contains true)
    (hp : T.Cheap F.taskPotential) (entry : H.Entry F)
    (scope : R.Raised F p e) (grant : Raised.Grant a p e r c v)
    (hd : 5 ≤ d) (send : H.Sends D y a)

def meeting_call :
    Branch.Fragment go (T.request A B).Reply (T.request A B).Good True
      (20480*F.activeMass true) 0
      ((Stage.exitWork a r.operation).eval (Scales.mk d).F j.measure) 1 :=
  ((Raised.route go scope grant (T.frame A B) hd (x.meeting_top C T A B)
    (x.meeting_size C T A B ord) (fun hn => send (T.frame A B)
      (x.meeting_edge C T A B ord models h hp entry ((T.frame A B).unfinished_mass hd hn)))).price
    (Raised.expense (r := r) hd (x.meeting_size C T A B ord)) le_rfl).adapt
    id (x.meeting_mass C T A B models h) le_rfl

def meeting (fee : ℕ) :
    Branch.Fragment go (Answer C.group) (fun z => values z = T.mergedSet A B) True
      (20480*F.activeMass true) 0
      ((Stage.exitWork a r.operation).eval (Scales.mk d).F j.measure + fee) 1 :=
  (x.meeting_call go C T A B ord models h hp entry scope grant hd send).finish
    (T.merged A B C.host) fee (fun _ hr => T.merged_exact A B C.host hr)

end RowSource

end GI.Faithful.Ordinary.Frame
