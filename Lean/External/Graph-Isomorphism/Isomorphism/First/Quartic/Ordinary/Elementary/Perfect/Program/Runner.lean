module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Program.Samples

@[expose] public section

/-!
# Replaying the orbit dialogue with its true event schedule

The trace is indexed by tickets, not by bare question words. This
retains the source of a ticket even when two words coincide.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Elementary.Task GI.Tasks

open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Source

variable (u : Source)

def Scheduled (m : ℕ) (r layer : Routine) (N : ℕ) (answer : Bits) :=
  ∀ w : Bits, w.length ≤ layer.fee N → ∃ n,
    Eval (schedule m u.s.a.d u.incoming u.outgoing) r.code
      (held u.input w) (held answer w) u.path n ∧ n ≤ r.fee N

theorem to_program {m : ℕ} {r layer : Routine} {N : ℕ}
    (h : u.Scheduled m r layer N (u.lastWord u.readChart)) :
    u.s.x.OrbitProgram u.eqn u.s.live.inside u.w u.hn u.s.a.visible m r.code
      u.input (Jobs.vectorReply u.N) (layer.fee N) (r.fee N) := by
  rw [← u.answer_eq] at h
  exact h

end Source

variable {ρ : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction ρ d}

theorem runner (t₀ : Raised.Plan) (good : TableRAM.EnumerationComputes T Timing.work) (layer : Routine) (m : ℕ) :
    ∃ r : Routine, ∀ (u : Source) (N : ℕ), u.s.a.t.rates = ρ →
      HEq u.s.a.S.tables (T u.s.a.d u.s.a.hd) → u.Registered →
      Cost.Resources u.s.a layer N → Cost.Charge u.s.a t₀ layer N →
        u.Scheduled m r layer N (u.lastWord u.readChart) := by
  obtain ⟨r,run⟩ := @Cost.PlaysOn.compile.{_,0} _ _ (Sample T)
    (fun z => z.u.programSource) (Sample.plays good) m t₀ layer
  refine ⟨r,?_⟩
  intro u N rate actual ok res bill
  let z : Sample T := ⟨u,rate,actual,res.valid⟩
  have hit : u.path.map (fun q => (u.incoming q,u.outgoing q)) = z.u.programSource.log :=
    u.log_eq ok
  have hr := run z u.path u.incoming u.outgoing hit N
    (Nat.le_trans (by decide : 1 ≤ 2) res.cap.two) (u.price res bill ok)
  dsimp only [z,Source.programSource,Cost.source] at hr
  exact hr

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
