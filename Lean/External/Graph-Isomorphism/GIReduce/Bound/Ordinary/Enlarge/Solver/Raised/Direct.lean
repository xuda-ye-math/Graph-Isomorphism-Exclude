module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Ledger

@[expose] public section

/-!
# Direct positive calls in a raised-top ordinary step

The root service receives exactly the terminal questions. All
unreached upper and restoration tasks use the existing typed ports.
In particular the two-copy frame is never itself made a recursive
request.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    {α : Type} {good : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

variable (h : R.Raised F p e) (U : Grant a p e r c j)
    {ht : F.Exact} {hd : 5 ≤ d} (H : OrdinaryPorts B x F ht hd)


def upper {v : Internal d} (G : Frame v) {n : ℕ} (edge : F.UpperEdge G n) (hc : n ≤ 4) :
    Branch.Fragment go v.Reply v.Good True G.taskMass 0
      ((exitWork a r.operation).eval (Scales.mk d).F u.measure) 1 :=
  (route go h U G hd edge.top.le (edge.in_scope hc a)
    (fun hn => H.send (.upper G edge hc hn))).price
    (expense (r := r) hd (edge.in_scope hc a)) le_rfl

variable (w : GeneratorCoset (u.cover.group × u.cover.group)) (ord : ExceptionalOrder.{0} d a)

def restoration (q : (F.earlyStage ht).Ticket w) :
    Request go (F.earlyStage ht) w ((exitWork a r.operation).eval (Scales.mk d).F u.measure) 1 q :=
  let s := F.earlyStage ht
  (route go h U q.frame hd (s.child_controls w q).1 (s.child_size w ord q)
    (fun hn => H.send (.restore w ⟨q,hn⟩))).price
    (expense (r := r) hd (s.child_size w ord q)) le_rfl

def early {m n : ℕ} (P : Comparison (F.earlyStage ht) w R c m n)
    (models : GI.CFSG.Factors) :
    Branch.Fragment go (Stage.Job.rows (s := F.earlyStage ht) w).Reply
      (Stage.Job.rows (s := F.earlyStage ht) w).Good True (2*(20480*F.activeMass false)) 0
      (4*fee u a r.operation + m +
        2*(exitWork a r.operation).eval (Scales.mk d).F u.measure) (n+2) :=
  P.fragment (restoration go h U H w ord) (fee u a r.operation) models

end Raised

end GI.Faithful.Ordinary.Frame
