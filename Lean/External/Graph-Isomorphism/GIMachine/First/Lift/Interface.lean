module

public import GIMachine.First.Interface

@[expose] public section

/-!
# Recovering paired generators from their first coordinates

The final table supplies a list of first-coordinate permutations.
Faithfulness makes every lift unique in the original paired group.
The interface permits any output order and arbitrary repetitions.
-/

namespace GI.RAM.First.Lift

open Window GraphIso GraphIso.Cost

abbrev Input := Ty.prod .nat (.prod .nat (.prod Columns Ty.gens))

def volume (p x m k : ℕ) := 16+p+x+m+k

def input {p x : ℕ} (ps ys : List (Table p × Table x)) : Input.denote :=
  (p,x,columns ps,(ys.map Prod.fst).map PermData.ofPerm)

structure Solver where
  entry : (var : Ty → Type) → var Input → Code var Columns
  entry_wf : ∀ {v w : Ty → Type} (a : v Input) (b : w Input),
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b)
  k : ℕ
  run : ∀ {p x : ℕ} (ps ys : List (Table p × Table x)),
      Set.InjOn Prod.fst (listGroup ps : Set (Table p × Table x)) → (∀ y ∈ ys, y ∈ listGroup ps) →
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (input ps ys))
        (columns ys) tr ∧ tr.localCost ≤ (volume p x ps.length ys.length)^k

end GI.RAM.First.Lift
