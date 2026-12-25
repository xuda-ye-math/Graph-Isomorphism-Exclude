module

public import GIMachine.First.Quartic.Projection.Listed.Machine

@[expose] public section

/-!
# Stack words for the equality traversal

A goal and an answer occupy one framed word each. Frames on the stack
contain the outstanding comparisons and all earlier answers. The first
bit of each stack entry distinguishes a left from a right return.
-/

namespace GI.RAM.QuarticProjection.Listed.Model

variable (M : Model)

def batch (b : M.Batch) : Bits :=
  Codec.nat.put b.depth ++ (Driver.frame (mask b.left) ++
    (Driver.frame (mask b.right) ++ (Driver.frame (M.goals b.todo) ++ M.results b.answers)))

def task : M.Task → Bits
  | .test n I p => false :: false :: (Codec.nat.put n ++ (Driver.frame (mask I) ++ M.coset p))
  | .scan b => false :: true :: M.batch b
  | .value z => true :: M.answer z

def stack (s : M.Stack) : Bits :=
  s.flatMap (fun v => v.1 :: Driver.frame (M.batch v.2))

def encode (x : M.State) : Bits := Driver.frame (M.task x.1) ++ M.stack x.2

theorem stack_cons (k : Bool) (b : M.Batch) (s : M.Stack) :
    M.stack ((k,b)::s) = k :: (Driver.frame (M.batch b) ++ M.stack s) := rfl

theorem goals_cons (p : M.Pair) (ps : List M.Pair) :
    M.goals (p::ps) = Driver.frame (M.coset p) ++ M.goals ps := rfl

theorem results_append (xs : List (Option M.Pair)) (z : Option M.Pair) :
    M.results (xs++[z]) = M.results xs ++ Driver.frame (M.answer z) := by
  simp only [results,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    Function.comp_apply,List.append_nil]

end GI.RAM.QuarticProjection.Listed.Model
