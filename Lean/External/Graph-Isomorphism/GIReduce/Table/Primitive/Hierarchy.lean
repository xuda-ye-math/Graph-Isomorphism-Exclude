module

public import GIReduce.Table.Primitive.Layer

@[expose] public section

/-!
# Evaluating all primitive levels

A call to the next level receives the computed matrix of complete
transporter entries. Neither an auxiliary action nor a group generated
by an earlier wreath product appears in that recursive call.
-/

namespace GI.Tables.Hierarchy

open GI.Faithful GI.Tables.PrimitiveCost

variable {G : Type} [Group G] {n d s k : ℕ} {r : Rates}
    {ρ : RightAction G (Fin n)} (R : Numbered d s G)
    (t : Tables.Input G) (hd : 1 ≤ d) (M : PrimitiveService r d k)

def visits : {n : ℕ} → {ρ : RightAction G (Fin n)} → Hierarchy ρ → ℕ
  | _, _, .single _ => 1
  | _, _, @Hierarchy.layer _ _ _ m _ _ _ _ _ up => m ^ 2 + visits up

theorem visits_le (H : Hierarchy ρ) : H.visits ≤ n ^ 3 := by
  induction H with
  | single => exact le_rfl
  | @layer n m _ _ _ _ h _ ih =>
    rw [visits]
    have he := Nat.pow_le_pow_left (show m + 1 ≤ n from h) 3
    have hx : (m + 1) ^ 3 = m ^ 2 + m ^ 3 + (2 * m ^ 2 + 3 * m + 1) := by ring
    rw [hx] at he
    omega

def run : {n : ℕ} → {ρ : RightAction G (Fin n)} → Hierarchy ρ →
    n ≤ t.rows → Cells G n → One.Dialogue r R t
  | _, _, .single _, _, c => .charge (t.measure R ^ r.operation) (.done (c 0 0))
  | _, _, .layer p hp _ up, hn, c =>
    (p.advance R c t hd hn hp M).bind (run up (le_trans p.parent_count hn))

variable (f : ∀ q : r.Request R t, q.val.Reply)
    (H : Hierarchy ρ) (hn : n ≤ t.rows) (c : Cells G n)

theorem run_exact (hm : M.Correct) (hc : Compatible ρ (entries c)) (hs : SmallCells s c)
    (h : Orbit.Valid f (H.run R t hd M hn c)) :
    Exact ((H.run R t hd M hn c).run f) (Matches ρ (entries c)) := by
  induction H with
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
  | layer p hp _ up ih =>
    rw [Orbit.Valid, run, Query.requests_bind, List.forall_mem_append] at h
    have he := p.advance_exact R c t hd hn hp M f hm hc hs h.1
    have hz := p.advance_compact R c t hd hn hp M f
    have hh := ih (le_trans p.parent_count hn) _ (he.symm ▸ p.compatible hc) hz h.2
    rw [Exact, he, p.solutions] at hh
    rw [run, Query.run_bind]
    exact hh

theorem run_compact (hs : SmallCells s c) :
    Compact s ((H.run R t hd M hn c).run f) := by
  induction H with
  | single => exact hs _ _
  | layer p hp _ up ih =>
    rw [run, Query.run_bind]
    exact ih _ _ (p.advance_compact R c t hd hn hp M f)

theorem run_within (hm : M.Priced) (hs : SmallCells s c) :
    let L := B R t r k
    Query.Within (fun q => q.val.measure R) f (H.run R t hd M hn c)
      ⟨H.visits * L ^ 20, H.visits * L ^ 2, L ^ 13⟩ := by
  induction H with
  | single =>
    dsimp only
    rw [run, visits, Nat.one_mul]
    refine ⟨?_, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩
    simp only [Query.localCost, Nat.add_zero]
    exact Size.up (two R t r k) (Size.one (op R t r k)) (by decide)
  | layer p hp _ up ih =>
    have he := p.advance_within R c t hd hn hp M f hm hs
    have hu := ih (le_trans p.parent_count hn) _ (p.advance_compact R c t hd hn hp M f)
    dsimp only
    rw [run, visits, Nat.add_mul, Nat.add_mul]
    exact Charges.bind (k := up.run R t hd M (le_trans p.parent_count hn)) he hu

end GI.Tables.Hierarchy
