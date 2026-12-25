module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Site

@[expose] public section

/-!
# Running the layers block against the physical selector

Each actual request is inside its interval. Its complete local charge
is bounded by that of this node, before one uses any global estimate.
Correctness of its reply follows from the recursively executed mixed
program on the actual child list.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Site

variable (a : Site)

def cost := (a.P.execute a.node).localCost a.f

def amount (q : a.Job) := (a.leg q).body.localCost a.f

theorem cost_eq :
    a.cost = a.stages.localCost a.answer + (a.path.map a.amount).sum := by
  erw [cost,a.opened,Query.localCost_bind]
  exact Query.localCost_substitute (fun q => (a.leg q).body) a.f a.stages

theorem amount_le (q : a.Job) (hq : q ∈ a.path) : a.amount q ≤ a.cost := by
  rw [a.cost_eq]
  exact (List.le_sum_of_mem (List.mem_map_of_mem (f := a.amount) hq)).trans
    (Nat.le_add_left _ _)

theorem good (hf : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z))
    (q : a.Job) (hq : q ∈ a.path) : q.Good (a.answer q) := by
  apply (a.leg q).valid a.f (a.used q hq) (fun z _ => hf z)
  intro child _ valid
  exact a.P.correct _ a.f (program_correct a.S a.h a.T a.L) valid

variable (m : ℕ) (E : Format) (c : Controller) (N : ℕ)

def Layers : Prop :=
  ∃ n, Eval (schedule m a.d (E.input a.j.measure) (E.output a.j.measure a.answer))
    c.layers.code (slot (regular a.R a.y))
    (slot (a.y.job.encodeReply (a.stages.run a.answer))) a.path n ∧ n ≤ c.layers.fee N

def Performs {α : Type} {ok : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    (route : Arm) (z : Payload α)
    (g : Branch.Fragment a.go α ok guard mass eqns work calls) : Prop :=
  Run a.wire a.P a.f a.node m a.d (c.arm route).code z.input (z.reply (g.body.run a.f))
    (g.visits a.f) (g.body.requests a.f) (c.layers.fee N) ((c.arm route).fee N)

def Part (q : a.Job) := a.Performs m c N (arm q) (E.word a.j.measure q) (a.leg q)

theorem local_run (hN : 1 ≤ N) (outer : a.Layers m E c N)
    (sub : ∀ q ∈ a.path, a.Part m E c N q) :
    a.wire.Local a.P a.f a.node m a.d c.combined.code (regular a.R a.y) (c.combined.fee N) := by
  obtain ⟨n,run,hn⟩ := outer
  rw [← a.result] at run
  exact c.local_run (arm := fun q : a.Job => arm q)
    (input := fun q => (E.word a.j.measure q).input)
    (output := E.output a.j.measure a.answer) hN run hn a.trace a.requests sub

end Site

end GI.Quartic.OrdinaryRAM.Regular

