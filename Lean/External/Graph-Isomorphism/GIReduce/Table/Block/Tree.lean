module

public import GIReduce.Table.Block.Merge

@[expose] public section

/-!
# Bottom-up evaluation of short block trees

A tree here stores equivariant layers ending in one root. Its data concern
only the point action, independently of the table entries and any oracle
answers. Every parent pair is computed once. The complete next matrix
is passed to the next layer on exactly the same base group.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {d s n : ℕ}

/-- Each nonterminal layer strictly reduces the number of points. -/
inductive Tree (d : ℕ) : {n : ℕ} → RightAction G (Fin n) → Type
  | single (ρ : RightAction G (Fin 1)) : Tree d ρ
  | layer {n m : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
      (p : Layer ρ σ) (short : p.Short d) (decrease : m < n) (upper : Tree d σ) : Tree d ρ

namespace Tree

variable {ρ : RightAction G (Fin n)} (R : Numbered d s G)
    (r : Rates) (t : Tables.Input G)

def visitCount : {n : ℕ} → {ρ : RightAction G (Fin n)} → Tree d ρ → ℕ
  | _, _, .single _ => 1
  | _, _, @Tree.layer _ _ _ _ m _ _ _ _ _ up => m ^ 2 + up.visitCount

theorem count (T : Tree d ρ) : T.visitCount ≤ n ^ 3 := by
  induction T with
  | single => exact le_rfl
  | @layer n m _ _ p _ h up ih =>
    rw [visitCount]
    have he := Nat.pow_le_pow_left (show m + 1 ≤ n from h) 3
    have hx : (m + 1) ^ 3 = m ^ 2 + m ^ 3 + (2 * m ^ 2 + 3 * m + 1) := by ring
    rw [hx] at he
    omega

def program : {n : ℕ} → {ρ : RightAction G (Fin n)} → Tree d ρ →
    Cells G n → One.Dialogue r R t
  | _, _, .single _, c => .charge (t.measure R ^ r.operation) (.done (c 0 0))
  | _, _, .layer p h _ up, c => (p.merge R c r t h).bind (program up)

variable (f : ∀ q : r.Request R t, q.val.Reply) (T : Tree d ρ)

theorem exact_result (c : Cells G n) (hc : Compatible ρ (entries c))
    (h : ∀ q ∈ (T.program R r t c).requests f, q.val.Good s (f q)) :
    Exact ((T.program R r t c).run f) (Matches ρ (entries c)) := by
  induction T with
  | single ρ =>
    change entries c 0 0 = _
    ext g
    constructor
    · intro hg i
      rw [Subsingleton.elim (ρ.act i g) 0, Subsingleton.elim i 0]
      exact hg
    · intro hg
      have hi := hg 0
      rw [Subsingleton.elim (ρ.act 0 g) 0] at hi
      exact hi
  | @layer _ _ _ σ p hs _ up ih =>
    rw [program, Query.requests_bind, List.forall_mem_append] at h
    have he := p.merge_exact R c r t hs f hc.ternary h.1
    have hm := ih _ (he.symm ▸ p.compatible hc) h.2
    rw [Exact, he, p.solutions] at hm
    rw [program, Query.run_bind]
    exact hm

theorem compact (c : Cells G n) (hc : SmallCells s c) :
    Compact s ((T.program R r t c).run f) := by
  induction T with
  | single => exact hc _ _
  | layer p hs _ up ih =>
    rw [program, Query.run_bind]
    exact ih _ (p.merge_compact R c r t hs f)

theorem within (c : Cells G n) (hc : SmallCells s c) (hn : n ≤ t.rows) :
    Query.Within (fun q => q.val.measure R) f (T.program R r t c)
      ⟨T.visitCount * t.measure R ^ (15 + r.operation), T.visitCount, t.measure R ^ 13⟩ := by
  induction T with
  | single =>
    have hN := t.min_measure R
    rw [program, visitCount, Nat.one_mul]
    refine ⟨?_, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩
    simp only [Query.localCost, Nat.add_zero]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  | layer p hs _ up ih =>
    have he := p.merge_within R c r t hs f hn hc
    have hu := ih _ (p.merge_compact R c r t hs f) (le_trans p.parent_count hn)
    rw [program, visitCount, Nat.add_mul]
    exact Charges.bind (k := up.program R r t) he hu

end Tree

end GI.Tables
