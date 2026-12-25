module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Packet
public import Isomorphism.First.Quartic.Ordinary.Residual.Handler

@[expose] public section

/-!
# One or two tag bits for the three local routines

Dispatch affects no request, child address or reply. Its extra local
cost is at most six elementary steps.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.RAM GI.Tasks GI.Quartic.OrdinaryRAM
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Eval)

universe p r

variable {B : Branch.{p,r,0}} {Q : Type} {R : Q → Type}
    (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (x : B.Node)
    {k d fee : ℕ} {input : Bits}

def select (yes no : Block) : Block :=
  .branch (.top 0) (.seq (.basic (.op (.pop 0))) yes) (.seq (.basic (.op (.pop 0))) no)

def switch (code : Kind → Block) := select (select (code .attachment) (code .chart)) (code .vector)

private theorem pop (b : Bool) (w : Bits) :
    Batch (.op (.pop 0)) (GI.Quartic.OrdinaryRAM.slot (k := k) (d := d) (b :: w)) (GI.Quartic.OrdinaryRAM.slot w) 1 := by
  intro a
  have h := Executes.op (a.base.set 0 (b :: w)) (.pop 0)
  rw [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

theorem select_run (yes no : Block) (b : Bool)
    (h : W.Local P f x k d (if b then yes else no) input fee) :
    W.Local P f x k d (select yes no) (b :: input) (3 + fee) := by
  obtain ⟨l,n,hr,hn,hc,he⟩ := h
  refine ⟨l,1+(1+1+n),?_,by omega,hc,he⟩
  apply Eval.branch (f := b) (fun _ => rfl)
  have hw := Eval.seq (.basic (pop b input) (W.clean P f x k d input)) hr
  cases b <;> exact hw

theorem switch_run (code : Kind → Block) (kind : Kind)
    (h : W.Local P f x k d (code kind) input fee) :
    W.Local P f x k d (switch code) (tag kind input) (6 + fee) := by
  cases kind with
  | vector =>
    obtain ⟨l,n,hr,hn,hc,he⟩ := select_run W P f x (select (code .attachment) (code .chart))
      (code .vector) false h
    exact ⟨l,n,hr,by omega,hc,he⟩
  | chart =>
    have h₁ := select_run W P f x (code .attachment) (code .chart) false h
    rw [show 6 + fee = 3 + (3 + fee) by omega]
    exact select_run W P f x (select (code .attachment) (code .chart)) (code .vector) true h₁
  | attachment =>
    have h₁ := select_run W P f x (code .attachment) (code .chart) true h
    rw [show 6 + fee = 3 + (3 + fee) by omega]
    exact select_run W P f x (select (code .attachment) (code .chart)) (code .vector) true h₁

end GI.Quartic.Large.Linear.Jobs
