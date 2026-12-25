module

public import GIReduce.Table.Block.Cost
public import GIReduce.Table.Collect

@[expose] public section

/-!
# Computing a complete layer of the block tree

Tabulate all ordered parent pairs using the previous matrix as read-only
input. The next matrix has the correct rectangle law on valid traces.
Every trace yields compressed cells. The cost is the number of ordered
pairs times the uniform pair charge.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {n m d s : ℕ}

abbrev Cells (G : Type) (n : ℕ) := Fin n → Fin n → Answer G

namespace Layer

variable {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (c : Cells G n)
    (r : Rates) (t : Tables.Input G)

def Short (d : ℕ) := ∀ a, (p.children a).points.length ≤ d

instance : Decidable (p.Short d) :=
  inferInstanceAs (Decidable (∀ a, (p.children a).points.length ≤ d))

def pairs (m : ℕ) := (List.finRange m).product (List.finRange m)

theorem pairs_length : (pairs m).length = m ^ 2 := by
  exact (List.length_product (List.finRange m) (List.finRange m)).trans (by simp [Nat.pow_two])

theorem pairs_mem (a b : Fin m) : (a,b) ∈ pairs m := by simp [pairs]

variable (hd : p.Short d)

def askPair (k : Fin m × Fin m) : One.Dialogue r R t :=
  p.expand R k.1 k.2 c r t (hd k.1)

def merge : Query (fun q : r.Request R t => q.val.Reply) (Cells G m) :=
  (Collect.fill none (p.askPair R c r t hd) (pairs m)).bind fun grid =>
    .done (fun a b => grid (a,b))

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem merge_apply (a b : Fin m) :
    (p.merge R c r t hd).run f a b = (p.expand R a b c r t (hd a)).run f := by
  rw [merge, Query.run_bind, Query.run, Collect.at_index _ _ _ _ (pairs_mem a b)]
  rfl

theorem merge_requests :
    (p.merge R c r t hd).requests f =
      (pairs m).flatMap fun k => (p.askPair R c r t hd k).requests f := by
  rw [merge, Query.requests_bind, Query.requests, List.append_nil, Collect.requests]

theorem merge_exact (hc : Rectangle (entries c))
    (h : ∀ q ∈ (p.merge R c r t hd).requests f, q.val.Good s (f q)) :
    entries ((p.merge R c r t hd).run f) = p.table (entries c) := by
  rw [merge_requests] at h
  funext a b
  rw [entries, merge_apply]
  exact p.correct R a b c r t (hd a) f hc (fun q hq =>
    h q (List.mem_flatMap.mpr ⟨(a,b), pairs_mem _ _, hq⟩))

theorem merge_compact : SmallCells s ((p.merge R c r t hd).run f) := by
  intro a b
  rw [merge_apply]
  exact p.compact R _ _ _ _ _ _ _

theorem merge_within (hn : n ≤ t.rows) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (p.merge R c r t hd)
      ⟨m ^ 2 * t.measure R ^ (15 + r.operation), m ^ 2, t.measure R ^ 13⟩ := by
  have he := Collect.within none (p.askPair R c r t hd) f (pairs m)
    (b := One.limits r.operation (t.measure R)) (size := fun q => q.val.measure R)
    (fun k _ => p.within R k.1 k.2 c r t _ hn f hc)
  rw [pairs_length] at he
  simp only [One.limits, Nat.mul_one] at he
  rw [merge, Query.Within, Query.requests_bind, Query.requests, List.append_nil,
    Query.localCost_bind, Query.localCost, Nat.add_zero]
  exact he

end Layer

end GI.Tables
