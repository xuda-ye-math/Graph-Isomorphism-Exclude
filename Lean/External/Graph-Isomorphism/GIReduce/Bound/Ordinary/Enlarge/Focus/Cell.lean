module

public import GIReduce.Bound.Ordinary.Enlarge.Focus.Join

@[expose] public section

/-!
# Computing an entry by all second-label images

Only one source label is used for each original row. Run through
all second target labels, then merge and compress their answers.
-/

namespace GI.Faithful.Linked.Input.Marked

open GI.Bound GI.Faithful.Ordinary

variable {G Q B : Type} [Group G] [Group Q] [DecidableEq G]
    {d m s k n l a : ℕ} {t : Input d m s k n G Q} (D : t.Marked l a B)
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (H : Access t l F c r p a B) (i j' : Fin k)
    (f : ∀ u : F.Request c, u.val.Reply)

def branch (q : Fin l) :=
  (D.probe i).send T (D.expanded H) (finProdFinEquiv (j',q))

def branches := Tables.Collect.fill none (D.branch T H i j') (List.finRange l)

def call : Query (fun u : F.Request c => u.val.Reply) (Answer G) :=
  .charge (D.mark.expanded.width^(16+r.operation)) <|
    (D.branches T H i j').bind fun R => .done (Mark.combine t R)

theorem call_short : Tables.Compact m ((D.call T H i j').run f) := by
  rw [call,Query.run,Query.run_bind,Query.run]
  exact Tables.shrink_compact _ _

theorem branches_at (q : Fin l) :
    (D.branches T H i j').run f q = (D.branch T H i j' q).run f :=
  Tables.Collect.at_index _ _ _ _ (List.mem_finRange _)

theorem branches_short (q : Fin l) :
    Tables.Compact m ((D.branches T H i j').run f q) := by
  rw [D.branches_at]
  exact (D.probe i).send_short T (D.expanded H) _ f

private theorem raw_bound {N : ℕ} (hn : 2 ≤ N) (hl : l ≤ N) (hm : m ≤ N) :
    l*m^2+l ≤ N^4 := by
  have h : l*m^2 ≤ N^3 := Tables.Size.mul (Tables.Size.one hl) (Nat.pow_le_pow_left hm 2)
  exact Tables.Size.plus hn h (Tables.Size.one hl)

theorem raw_length {z : GeneratorCoset G}
    (hz : GeneratorCoset.merge ((List.finRange l).map ((D.branches T H i j').run f)) = some z) :
    z.generators.length ≤ D.mark.expanded.width^4 := by
  have hk := Fin.pos i
  have hl : l ≤ D.mark.expanded.width :=
    (Nat.le_mul_of_pos_left l hk).trans (le_of_lt D.mark.expanded.dimensions.2.2.1)
  have hm : m ≤ D.mark.expanded.width := le_of_lt D.mark.expanded.dimensions.1
  have h := Mark.merge_length ((D.branches T H i j').run f) (D.branches_short T H i j' f) hz
  exact h.trans (raw_bound D.mark.expanded.minWidth hl hm)

theorem call_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ u ∈ (D.call T H i j').requests f, u.val.Good (f u)) :
    values ((D.call T H i j').run f) = t.cell i j' := by
  rw [call,Query.requests,Query.requests_bind,Query.requests,List.append_nil,
    branches,Tables.Collect.requests] at hf
  rw [call,Query.run,Query.run_bind,Query.run]
  apply D.mark.combine_exact i j'
  intro q
  rw [D.branches_at]
  exact (D.probe i).send_exact T (D.expanded H) _ f ht hp (fun u hu =>
    hf u (List.mem_flatMap.mpr ⟨q,List.mem_finRange _,hu⟩))

end GI.Faithful.Linked.Input.Marked
