module

public import GIReduce.Bound.LogSquared.Wide.LatePorts
public import GIReduce.Bound.LogSquared.Wide.Finish
public import GIReduce.Bound.LogSquared.Wide.Chain
public import GIReduce.Bound.Height.Meeting.Recovery

@[expose] public section

/-!
# A common comparison followed by up to two restorations

Use actual ports even if the doubled frame supplies the request.
The fourth-power reserve covers all three possible calls.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Track
variable {R : Frame j} {e : ℕ} {v : Internal d}
variable {y : Ticket R e} {H : Frame v}
open GI.Faithful.Linked
variable {g : Internal d} {F : Frame g} {X : Tariff.Auxiliary.{i}}
    (go : Respond R e X c w u (Sum.inl y))
    (main : GI.CFSG) (r : Reserve R e c u) (hd : 5 ≤ d) (he : 0 < e)
    (entry : y.frame.Entry F) (fee a : ℕ)

def meeting (x : F.RowSource) (h : x.Contains true)
    (C : (x.presented true).Common) (T : C.presented.Cuts)
    (A B : GeneratorCoset C.group) (hp : T.Cheap F.taskPotential) :
    Fragment go (Answer C.group) (fun z => values z = T.mergedSet A B)
      True (20480*F.activeMass true) 0 (returnCost j e a + fee) 1 :=
  ((restore go main r (common_child main he entry x h C T A B hp) hd a).adapt
    id (x.meeting_mass C T A B main.factors h) le_rfl).finish
    (T.merged A B C.host) fee (fun _ hr => T.merged_exact A B C.host hr)

variable (s : F.Stage true) (z : GeneratorCoset (g.cover.group × g.cover.group))
    (J : s.Joined z)

def ticket (t : J.Ticket) :
    Fragment go t.Reply t.job.Good True (20480*F.activeMass true) 0 (returnCost j e a) 1 :=
  (restore go main r (joined_child main he entry s z J t) hd a).adapt id
    (s.joined_mass z J main.factors t) le_rfl

abbrev Expanded (work calls : ℕ) :=
  Fragment go (Answer (s.PairedRows z)) (fun t => values t = s.expandedGoal z J)
    True (20480*F.activeMass true) 0 work calls

def recover {work calls : ℕ} (P : Expanded go s z J work calls) :
    Fragment go (Stage.Job.rows (s := s) z).Reply (Stage.Job.rows (s := s) z).Good
      True (2*(20480*F.activeMass true)) 0
      (work+3*fee+2*returnCost j e a) (calls+2*1) :=
  P.chain (J.answer fee) (ticket go main r hd he entry a s z J)
    (fun t ht f => s.joined_exact z J fee t f ht) (J.answer_price fee) (by decide)

end Track
end GI.LogSquared.Wide
end
