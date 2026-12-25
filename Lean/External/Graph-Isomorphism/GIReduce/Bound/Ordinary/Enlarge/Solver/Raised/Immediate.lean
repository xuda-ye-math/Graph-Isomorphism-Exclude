module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Fragments

@[expose] public section

/-!
# A concrete terminal or recursive fragment

When the linear test reaches the top, submit the single pure-top
question in the root language. Otherwise the test supplies a proof
of positive mass and a typed port provides the recursive child.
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
    {v : Internal d} (G : Frame v) (hd : 5 ≤ d)
    (ht : G.topLog ≤ F.topLog)
    (hb : v.measure ≤ (ticketMeasure a).eval (Scales.mk d).P u.measure)


def direct (hn : G.Reached hd) : R.ShortProgram c v.Reply :=
  .ask ⟨_,h.allowed U G hd ht hb hn⟩ fun z =>
    let p := G.process hd r.operation z
    .charge p.2 (.done p.1)

theorem direct_valid (hn : G.Reached hd) (f : R.ShortAnswers c)
    (hf : ValidShort f (h.direct U G hd ht hb hn)) :
    v.Good ((h.direct U G hd ht hb hn).run f) :=
  G.process_good hd r.operation _ (hf _ List.mem_cons_self)

theorem direct_work (hn : G.Reached hd) (f : R.ShortAnswers c) :
    (h.direct U G hd ht hb hn).localCost f ≤
      (returnPrice r.operation).eval (Scales.mk d).F v.measure := by
  rw [direct,Query.localCost,Query.localCost,Query.localCost,add_zero]
  exact G.process_price hd r.operation _

theorem direct_fee :
    G.actualFee hd r.operation 0 ≤ (returnPrice r.operation).eval (Scales.mk d).F v.measure := by
  have hh := Monomial.plus_eval (Internal.linearPrice r.operation) (reading r.operation)
    (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans v.min_measure)
  exact (G.actualFee_bound hd r.operation (Nat.zero_le _)).trans ((Nat.le_add_right _ _).trans hh)

def route (port : ¬ G.Reached hd → B.Port x v.Reply v.Good G.taskMass) :
    Branch.Fragment go v.Reply v.Good True G.taskMass 0
      ((returnPrice r.operation).eval (Scales.mk d).F v.measure) 1 :=
  if hn : G.Reached hd then
    Branch.Fragment.terminal go (h.direct U G hd ht hb hn)
      (fun f _ => h.direct_valid U G hd ht hb hn f)
      (fun f _ => h.direct_work U G hd ht hb hn f) (fun _ _ => le_rfl)
  else
    (((port hn).fragment go True 0 0 0).charge
      (G.actualFee hd r.operation 0)).price (direct_fee (r := r) G hd) (by decide)

include hb hd in
theorem expense :
    (returnPrice r.operation).eval (Scales.mk d).F v.measure ≤
      (exitWork a r.operation).eval (Scales.mk d).F u.measure := by
  rw [exitWork,Monomial.substitute_eval]
  exact Monomial.mono_size _ _ (hb.trans ((ticketMeasure a).work_eval
    (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _))

end Raised

end GI.Faithful.Ordinary.Frame
