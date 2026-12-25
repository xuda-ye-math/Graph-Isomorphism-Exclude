module

public import GIReduce.LogSquared.Positions.BlockStageTrace
public import GIReduce.LogSquared.Positions.BlockVisit

@[expose] public section

/-!
# Combining different recursive request families with their exact adaptive traces
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Phases
variable {I J R S : Type} {P : I → Type} {Q : J → Type}

def Answer (P : I → Type) (Q : J → Type) : I ⊕ J → Type
  | .inl i => P i
  | .inr j => Q j

variable (P Q)

def first (i : I) : Query (Answer P Q) (P i) :=
  .ask (.inl i) Query.done

def second (j : J) : Query (Answer P Q) (Q j) :=
  .ask (.inr j) Query.done

variable {P Q} (a : Query P R) (b : R → Query Q S)

def both : Query (Answer P Q) S :=
  (a.substitute (first P Q)).bind fun r => (b r).substitute (second P Q)

variable (f : ∀ i, Answer P Q i) (d : I → ℕ) (e : J → ℕ)

def left (i : I) : P i := f (.inl i)
def right (j : J) : Q j := f (.inr j)

theorem price :
    ((both a b).requests f).map (Sum.elim d e) =
      (a.requests (left f)).map d ++ ((b (a.run (left f))).requests (right f)).map e := by
  rw [both, Query.requests_bind, Query.run_substitute, Query.requests_substitute,
    Query.requests_substitute, List.map_append]
  apply congrArg₂ (· ++ ·)
  · change ((a.requests (left f)).flatMap _).map _ = _
    generalize a.requests (left f) = l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,List.map_append,ih]; rfl
  · let t := b (a.run (left f))
    change ((t.requests (right f)).flatMap _).map _ = (t.requests (right f)).map _
    generalize t.requests (right f) = l
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.flatMap_cons,List.map_append,ih]; rfl

end Phases

end Blocks

end Mixed
end GI.LogSquared.Positions
end

