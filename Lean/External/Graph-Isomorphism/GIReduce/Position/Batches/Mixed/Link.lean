module

public import GIReduce.Query.Substitute

@[expose] public section

/-!
# Linking two dialogues with different question types
-/

namespace GI.Position.Batches.Mixed

variable {Q R α β : Type*} (A : Q → Type) (B : R → Type)

abbrev Both : Q ⊕ R → Type
  | .inl q => A q
  | .inr r => B r

variable {A B} (f : ∀ p, Both A B p)

def first (q : Q) : A q := f (.inl q)
def second (r : R) : B r := f (.inr r)

variable (p : Query A α) (k : α → Query B β)

def link : Query (Both A B) β :=
  (p.substitute (fun q => Query.request (.inl q))).bind fun x =>
    (k x).substitute (fun r => Query.request (.inr r))

theorem link_run : (link p k).run f = (k (p.run (first f))).run (second f) := by
  rw [link,Query.run_bind,Query.run_substitute,Query.run_substitute]
  rfl

theorem link_trace : (link p k).requests f =
    (p.requests (first f)).map Sum.inl ++
    ((k (p.run (first f))).requests (second f)).map Sum.inr := by
  rw [link,Query.requests_bind,Query.requests_substitute,Query.requests_substitute,
    Query.run_substitute,List.map_eq_flatMap,List.map_eq_flatMap]
  rfl

theorem link_left {Y : Type*} (pick : Q → Option Y) :
    ((link p k).requests f).filterMap (fun q => q.getLeft?.bind pick) =
      (p.requests (first f)).filterMap pick := by
  rw [link_trace,List.filterMap_append,List.filterMap_map,List.filterMap_map,
    (List.filterMap_eq_nil_iff (f := (fun q : Q ⊕ R => q.getLeft?.bind pick) ∘ Sum.inr)).mpr
      (fun _ _ => rfl),List.append_nil]
  rfl

theorem link_count {a b : ℕ} (hp : (p.requests (first f)).length ≤ a)
    (hk : ∀ x, ((k x).requests (second f)).length ≤ b) :
    ((link p k).requests f).length ≤ a+b := by
  rw [link_trace,List.length_append,List.length_map,List.length_map]
  exact Nat.add_le_add hp (hk _)

end GI.Position.Batches.Mixed
