module

public import GIReduce.Bound.LogSquared.Initial

@[expose] public section

/-!
# Small-index projection without the old exhaustive shortcut

The earlier projection dispatch may enumerate a group of order up to
two to the power d. Here the projection algorithm supplies a charged
answer on the original small-index promise, including that range.
-/

namespace GI.LogSquared
open GI.Bound GI.Faithful
open GI.Quartic (Request ProposedReply localSize projection_allowed)
open GI.LogSquaredBudget (sum)

structure Project (d k : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : SmallIndex k N t → t.Reply × ℕ

namespace Project
variable {p : Parameters} {d k a b : ℕ}

def Correct (S : Project d k) : Prop := ∀ n (t : TopQuestion d) h, t.Good (S.run n t h).1

def Priced (S : Project d k) (a b : ℕ) : Prop :=
  ∀ n t h, (S.run n t h).2 ≤ LogSquaredBudget a b n d

variable (hd : 5 ≤ d) (S : Project d p.index) (j : Internal d) (r : Request p j)

def resolve : Query (ProposedReply p j) r.val.Reply :=
  let z := S.run (localSize j r) r.val.topQuestion (projection_allowed j r)
  .charge (z.2 + r.val.fee p.mapPower z.1) (Quartic.diagonal hd j r z.1)

variable (f : ∀ y, ProposedReply p j y)

theorem sound (hs : S.Correct)
    (hf : ∀ y ∈ (resolve hd S j r).requests f, y.val.Good (f y)) :
    r.val.Good ((resolve hd S j r).run f) :=
  Quartic.diagonal_correct hd j r f _ (hs _ _ _) hf

theorem branching : ((resolve hd S j r).requests f).length ≤ 1 :=
  (Quartic.diagonal_cost hd j r f (S.run _ _ (projection_allowed j r)).1).2.1

theorem degree (y : Quartic.Second p j) (hy : y ∈ (resolve hd S j r).requests f) :
    y.val.degree = r.val.squareDegree := by
  unfold resolve at hy
  rw [Query.requests] at hy
  unfold Quartic.diagonal at hy
  split at hy
  · exact False.elim (List.not_mem_nil hy)
  · obtain rfl := List.mem_singleton.mp hy
    rfl

theorem price (hs : S.Correct) (hp : S.Priced a b) :
    (resolve hd S j r).localCost f ≤
      LogSquaredBudget (a+0) (b+(8+p.mapPower)+1) (localSize j r) d := by
  let N := localSize j r
  let z := S.run N r.val.topQuestion (projection_allowed j r)
  change z.2+r.val.fee p.mapPower z.1+(Quartic.diagonal hd j r z.1).localCost f ≤ _
  rw [(Quartic.diagonal_cost hd j r f z.1).1,Nat.add_zero]
  have hn : r.val.measure ≤ N := le_max_right _ _
  refine sum (hp _ _ _) ((r.val.fee_le hn p.mapPower z.1 (hs _ _ _)).trans ?_)
  exact (Nat.pow_le_pow_left (Nat.le_add_right N 2) _).trans (Exact.ordinary _ _ _)

variable (T : Quartic.TrivialTop p d)

def reduce : Query (ProposedReply p j) j.Reply :=
  (T.expand j).substitute (resolve hd S j)

theorem correct (ht : T.Correct) (hs : S.Correct)
    (hf : ∀ y ∈ (reduce hd S j T).requests f, y.val.Good (f y)) :
    j.Good ((reduce hd S j T).run f) := by
  rw [reduce,Query.run_substitute]
  apply ht
  intro r hr
  apply sound hd S j r f hs
  intro y hy
  apply hf y
  rw [reduce,Query.requests_substitute]
  exact List.mem_flatMap.mpr ⟨r,hr,hy⟩

theorem calls :
    ((reduce hd S j T).requests f).length ≤
      ((T.expand j).requests (Query.induced (resolve hd S j) f)).length := by
  rw [reduce,Query.requests_substitute]
  exact (Query.flatMap_length_le _ _ 1 (fun r _ => branching hd S j r f)).trans
    (Nat.mul_one _).le

end Project
end GI.LogSquared
