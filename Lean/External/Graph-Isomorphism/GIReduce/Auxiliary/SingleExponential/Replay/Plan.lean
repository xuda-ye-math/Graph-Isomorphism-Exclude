module

public import GIReduce.Auxiliary.SingleExponential.Recursion.Solve

@[expose] public section

/-!
# The ordered requests of a restriction computation

Exact comparisons and normalized restrictions are separate jobs. Only the
first kind can continue the original comparison. The children of each job
describe the actual execution. Their order can depend on earlier answers.
The bit machine will compute one next command from the completed prefix.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Recursion.Contract

open Normalization GI.FiniteAlgebra.Transport GI.Position.BudgetTest

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    (D : Contract.{u,v} B read c)

inductive Job where
  | compare (x : Node B read)
  | restrict (x : Node B read) (h : D.Normal x)

def Job.node : D.Job → Node B read
  | .compare x => x
  | .restrict x _ => x

variable (x : Node B read)

def service : x.Service c := fun y _ => D.solve y

def result := (D.solve x).value.answer

def ruling (h : D.Normal x) := (D.find x h (D.service x)).value

def continuation : x.Restriction → List D.Job
  | .empty _ => []
  | .full _ => []
  | .proper l z hs _ _ => [.compare (x.change (x.frame.cut l z hs.le))]

def comparisons : Split x.frame ⊕ D.Normal x → List D.Job
  | .inl b => b.expand.map fun y => .compare (x.change y)
  | .inr h => .restrict x h :: D.continuation x (D.ruling x h)

def probeAnswer {k : Kind x.size} (y : x.Child c k) : y.val.Answer :=
  (D.solve y.val).value

def requests : x.Instruction D.Normal c → List D.Job
  | .terminal _ => []
  | .smaller y hn _ _ _ => [.restrict y hn]
  | .family _ calls _ =>
    (calls.requests (D.probeAnswer x)).map fun y => .compare y.val

def children : D.Job → List D.Job
  | .compare x => D.comparisons x (D.inspect x)
  | .restrict x h => D.requests x (D.restrict x h)

def reply : x.Instruction D.Normal c → x.Restriction
  | .terminal r => r
  | .smaller y hn _ _ convert => convert (D.ruling y hn)
  | .family _ calls _ => calls.run (D.probeAnswer x)

theorem ruling_eq (h : D.Normal x) : D.ruling x h = D.reply x (D.restrict x h) := by
  rw [ruling,find]
  cases D.restrict x h with
  | terminal => rfl
  | smaller => rfl
  | family k calls count =>
    let f := fun y : x.Child c k => (D.probeAnswer x y,(D.solve y.val).receipt)
    exact congrArg Execution.value (Execution.run_eq f calls)

def restored : x.Restriction → Option (GeneratorCoset (read x.p).G)
  | .empty _ => none
  | .full _ => some ⟨x.frame.l,x.frame.z⟩
  | .proper l z hs _ _ => D.result (x.change (x.frame.cut l z hs.le))

def combined (b : Split x.frame) :=
  shorten (read x.p).D.test
    (GeneratorCoset.merge (b.expand.map fun y => D.result (x.change y)))

def resolve : Split x.frame ⊕ D.Normal x → Option (GeneratorCoset (read x.p).G)
  | .inl b => D.combined x b
  | .inr h => D.restored x (D.ruling x h)

theorem result_eq : D.result x = D.resolve x (D.inspect x) := by
  rw [result,solve]
  cases D.inspect x with
  | inl b =>
    let value : Frame B (read x.p) → Option (GeneratorCoset (read x.p).G) :=
      fun y => D.result (x.change y)
    let run := fun y : {y // y ∈ b.expand} =>
      (value y.val,(D.solve (x.change y.val)).receipt)
    have eq : (Receipt.collect run b.expand.attach).1 = b.expand.map value :=
      (congrArg Prod.fst (Receipt.collect_eq run b.expand.attach)).trans
        (List.attach_map_val (l := b.expand) (f := value))
    exact congrArg (fun l => shorten (read x.p).D.test (GeneratorCoset.merge l)) eq
  | inr h =>
    change (x.resume (D.service x) (D.ruling x h)).value.answer =
      D.restored x (D.ruling x h)
    cases D.ruling x h <;> rfl

end GI.Auxiliary.SingleExponential.Recursion.Contract
