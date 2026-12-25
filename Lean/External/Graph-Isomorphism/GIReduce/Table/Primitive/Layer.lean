module

public import GIReduce.Table.Primitive.DispatchCost

@[expose] public section

/-!
# Building a matrix across a primitive layer

Answers are collected for every ordered pair. Correctness of the common
matrix and bounds on its cell lists are separate invariants. Only the
former depends on valid replies.
-/

namespace GI.Tables.Layer

open GI.Faithful GI.Tables.PrimitiveCost

variable {G : Type} [Group G] {n m d s k : ℕ} {r : Rates}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (c : Cells G n)
    (t : Tables.Input G) (hd : 1 ≤ d) (hn : n ≤ t.rows)
    (hp : ∀ a, (p.children a).action.Primitive)
    (M : PrimitiveService r d k)

def visit (ij : Fin m × Fin m) :=
  p.resolve R ij.1 ij.2 c t hd hn (hp ij.1) M

def advance : Query (fun q : r.Request R t => q.val.Reply) (Cells G m) :=
  (Collect.fill none (p.visit R c t hd hn hp M) (pairs m)).bind fun grid =>
    .done fun a b => grid (a,b)

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem advance_apply (a b : Fin m) :
    (p.advance R c t hd hn hp M).run f a b = (p.resolve R a b c t hd hn (hp a) M).run f := by
  rw [advance, Query.run_bind, Query.run, Collect.at_index _ _ _ _ (pairs_mem a b)]
  rfl

theorem advance_exact (hm : M.Correct) (hc : Compatible ρ (entries c)) (hs : SmallCells s c)
    (h : ∀ q ∈ (p.advance R c t hd hn hp M).requests f, q.val.Good s (f q)) :
    entries ((p.advance R c t hd hn hp M).run f) = p.table (entries c) := by
  rw [advance, Query.requests_bind, Query.requests, List.append_nil, Collect.requests] at h
  funext a b
  rw [entries, advance_apply]
  exact p.resolve_exact R a b c t hd hn (hp a) M f hm hc hs (fun q hq =>
    h q (List.mem_flatMap.mpr ⟨(a,b), pairs_mem _ _, hq⟩))

theorem advance_compact : SmallCells s ((p.advance R c t hd hn hp M).run f) := by
  intro a b
  rw [advance_apply]
  exact p.resolve_compact R _ _ _ _ _ _ _ _ _

theorem advance_within (hm : M.Priced) (hc : SmallCells s c) :
    let L := B R t r k
    Query.Within (fun q => q.val.measure R) f (p.advance R c t hd hn hp M)
      ⟨m ^ 2 * L ^ 20, m ^ 2 * L ^ 2, L ^ 13⟩ := by
  let L := B R t r k
  have he := Collect.within none (p.visit R c t hd hn hp M) f (pairs m)
    (b := ⟨L ^ 20, L ^ 2, L ^ 13⟩) (size := fun q => q.val.measure R)
    (fun ij _ => p.resolve_bound R ij.1 ij.2 c t hd hn (hp ij.1) M f hm hc)
  rw [pairs_length] at he
  dsimp only
  rw [advance, Query.Within, Query.requests_bind, Query.requests, List.append_nil,
    Query.localCost_bind, Query.localCost, Nat.add_zero]
  exact he

end GI.Tables.Layer
