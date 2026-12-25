module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Joined.Chain
public import GIReduce.Bound.Height.Joined.Edge
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Immediate

@[expose] public section

/-!
# Terminal and recursive dispatch for the late stage

The common expanded comparison has budget for its own recursive
ordinary call. Both later restorations may make a further call.
Charging each at the same individual mass still fits in the
existing fourth-power allowance for late row work.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    (s : F.Stage true) (w : GeneratorCoset (u.cover.group × u.cover.group))
    (J : s.Joined w) (hd : 5 ≤ d)

abbrev Expanded (work calls : ℕ) :=
  Branch.Fragment go (Answer (s.PairedRows w)) (fun z => values z = s.expandedGoal w J)
    True (20480*F.activeMass true) 0 work calls

abbrev JoinedPorts (B : Branch.{n,i,0}) (x : B.Node) :=
  ∀ t : J.Ticket, ¬ t.frame.Reached hd → B.Port x t.Reply t.job.Good t.frame.taskMass

variable (ord : ExceptionalOrder.{0} d a) (models : GI.CFSG.Factors)
    (h : R.Raised F p e) (U : Raised.Grant a p e r c j) (send : s.JoinedPorts w J hd B x)

def joined_ticket (t : J.Ticket) :
    Branch.Fragment go t.Reply t.job.Good True (20480*F.activeMass true) 0
      ((exitWork a r.operation).eval (Scales.mk d).F u.measure) 1 :=
  ((Raised.route go h U t.frame hd (s.joined_top w J t) (s.joined_size w J ord t)
    (send t)).price (Raised.expense (r := r) hd (s.joined_size w J ord t)) le_rfl).adapt
    id (s.joined_mass w J models t) le_rfl

def joined_fragment {work calls : ℕ} (P : s.Expanded go w J work calls) (fee : ℕ) :
    Branch.Fragment go (Job.rows (s := s) w).Reply (Job.rows (s := s) w).Good
      True (2*(20480*F.activeMass true)) 0
      (work+3*fee+2*(exitWork a r.operation).eval (Scales.mk d).F u.measure) (calls+2*1) :=
  P.chain (J.answer fee) (s.joined_ticket go w J hd ord models h U send)
    (fun z hz f => s.joined_exact w J fee z f hz) (J.answer_price fee) (by decide)

end GI.Faithful.Ordinary.Frame.Stage
