module

public import Isomorphism.LogSquared.ExplicitRAM.Service

@[expose] public section

/-!
# The explicit action controller on the original word

Both polynomial preparation and adaptive transport preserve the
caller's live registers. The scale is generated only after preparation.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

open GI.LogSquared.Feedback

variable (main : GI.CFSG)

namespace Service

variable {k : ℕ} (S : Service (k+1))

abbrev quota (i : Input) := (S.job i).N

def X (i : Input) := (S.job i).deck main

def result (i : Input) := output i.C ((S.job i).solution main)

theorem matched :
    Implements k S.quota (fun i : Input => i.d) (fun i => i.after) (S.result main) := by
  have costs : Paid S.quota (degree (S.X main)) S.costs :=
    ⟨S.a,13*S.b,fun _ => le_rfl⟩
  have size : Paid S.quota (degree (S.X main)) (fun i => (S.quota i+2)^11) :=
    ((Paid.input _ _).add (Paid.const _ _ 2)).pow 11
  obtain ⟨a,b,count⟩ := Job.count_paid main
  obtain ⟨u,v,body⟩ := Job.body_paid main
  have tape := tape_bound (X := S.X main) ⟨a,b,fun i => count (S.job i)⟩ size costs
    (fun i => (S.job i).questions main) (S.calls main)
  exact install (X := S.X main) (ok := fun y => ∃ x : Transcript, x.deck main = y) (Transcript.available main)
    (fun i => ⟨(S.job i).session,rfl⟩) ⟨u,v,fun i => body (S.job i)⟩
    tape costs (S.calls main)

theorem block :
    Implements k S.quota (fun i : Input => i.d) (fun i => i.before) (S.result main) := by
  obtain ⟨P,t,prep⟩ := paid
  obtain ⟨Q,a,b,run⟩ := S.matched main
  refine ⟨(P k).seq Q,0+0+a,1+t+1+b+1,?_⟩
  intro i s hs clean
  have one := prep k i.d i.m i.C i.q s hs
  have two := run i s hs clean
  exact (one.seq two).mono (LogSquaredBudget.sum
    (LogSquaredBudget.sum (LogSquaredBudget.constant 1 _ _) le_rfl) le_rfl)

end Service

end GI.LogSquared.Explicit.Wire
end
