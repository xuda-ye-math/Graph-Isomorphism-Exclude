module

public import GIReduce.Query.Substitute

@[expose] public section

/-!
# Three successive dialogues with separate request types

The first stage saves the recursive replies. The second solves
independent intersections, and the last intersects with the branch.
Keeping the three traces distinct also separates the recursive count
from the calls to the intersection procedures.
-/

namespace GI.Position.Batches.Stages

universe u v w
variable {Q R S : Type*} (A : Q → Type u) (B : R → Type v) (C : S → Type w)

def Reply : Q ⊕ R ⊕ S → Type (max u v w)
  | .inl q => ULift.{max u v w} (A q)
  | .inr (.inl r) => ULift.{max u v w} (B r)
  | .inr (.inr s) => ULift.{max u v w} (C s)

variable {A B C} {α β γ : Type*}

def chain (p : Query A α) (m : α → Query B β) (n : β → Query C γ) :
    Query (Reply A B C) γ :=
  (p.substitute (fun q => .ask (.inl q) (fun a => .done a.down))).bind fun x =>
    ((m x).substitute (fun r => .ask (.inr (.inl r)) (fun b => .done b.down))).bind fun y =>
      (n y).substitute (fun s => .ask (.inr (.inr s)) (fun c => .done c.down))

variable (f : ∀ q, Reply A B C q)

def first (q : Q) : A q := (f (.inl q)).down
def middle (r : R) : B r := (f (.inr (.inl r))).down
def last (s : S) : C s := (f (.inr (.inr s))).down

variable (p : Query A α) (m : α → Query B β) (n : β → Query C γ)

theorem chain_run : (chain p m n).run f =
    (n ((m (p.run (first f))).run (middle f))).run (last f) := by
  simp only [chain,Query.run_bind,Query.run_substitute]
  rfl

theorem chain_requests :
    (chain p m n).requests f =
      (p.requests (first f)).map Sum.inl ++
      (((m (p.run (first f))).requests (middle f)).map (fun r => Sum.inr (Sum.inl r)) ++
      ((n ((m (p.run (first f))).run (middle f))).requests (last f)).map
        (fun s => Sum.inr (Sum.inr s))) := by
  simp only [chain,Query.requests_bind,Query.run_substitute,Query.requests_substitute,
    Query.requests,List.map_eq_flatMap]
  rfl

theorem chain_count {a b c : ℕ} (hp : (p.requests (first f)).length ≤ a)
    (hm : ∀ x, ((m x).requests (middle f)).length ≤ b)
    (hn : ∀ y, ((n y).requests (last f)).length ≤ c) :
    ((chain p m n).requests f).length ≤ a + (b+c) := by
  rw [chain_requests,List.length_append,List.length_map,List.length_append,
    List.length_map,List.length_map]
  exact Nat.add_le_add hp (Nat.add_le_add (hm _) (hn _))

end GI.Position.Batches.Stages
