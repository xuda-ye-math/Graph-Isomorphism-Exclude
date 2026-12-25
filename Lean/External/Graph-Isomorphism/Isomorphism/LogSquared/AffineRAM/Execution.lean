module

public import Isomorphism.LogSquared.AffineRAM.Uniform

@[expose] public section

/-! # Separate the number of internal visits from the external call budget -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
namespace Split
variable (E : Simple K j)
variable (x : Positive j)

abbrev fee := LogSquaredBudget E.a E.b x.N x.d

structure Record where
  answer : x.x.Reply
  log : Script
  visits : ℕ
  replay : Stack.Executes (rule E x.d) (room x) x.input (output x answer) log visits
  count : visits + 1 ≤ 2 * x.M.dimension
  budget : log.length ≤ x.M.dimension * fee E x
  events : ∀ z ∈ log, ∃ v : WindowCall.Request,
    v.width ≤ GI.LogSquared.Listed.limit x.d x.N E.l ∧ v.event K = z

variable {E x}
def Record.child (r : Record E x) : GI.Quartic.OrdinaryRAM.Call :=
  ⟨true,x.input,output x r.answer,r.log,r.visits⟩

theorem Record.ready (r : Record E x) : Stack.Ready (rule E x.d) (room x) r.child :=
  ⟨fun _ => r.replay,fun h => by contradiction⟩

variable (E x)
theorem execute (l : List GI.Quartic.OrdinaryRAM.Call) (a : x.x.Reply)
    (ok : Local E x (Stack.script l) (output x a))
    (good : ∀ e ∈ l, Stack.Ready (rule E x.d) (room x) e) :
    Stack.Executes (rule E x.d) (room x) x.input (output x a)
      (l.flatMap GI.Quartic.OrdinaryRAM.Call.log) (1 + Stack.weight l) :=
  Stack.execute (l := l) (R := rule E x.d) ⟨x,rfl,rfl,ok⟩
    (Reserve.input_bound x.toProblem) (fits x a) good rfl

def external (q : Bits × Bits) : GI.Quartic.OrdinaryRAM.Call := ⟨false,q.1,q.2,[q],0⟩

theorem external_ready (q : Bits × Bits) : Stack.Ready (rule E x.d) (room x) (external q) :=
  ⟨fun h => by contradiction, fun _ => ⟨rfl,rfl⟩⟩

theorem outside (l : Script) :
    (l.map external).flatMap GI.Quartic.OrdinaryRAM.Call.log = l ∧
    Stack.weight (l.map external) = 0 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons q l ih =>
    simp only [List.map_cons,List.flatMap_cons,Stack.weight_cons,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

end Split

end GI.LogSquared.ProjectionRAM.ModuleStep
end
