module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Walk.Branch
public import GIReduce.Bound.Ordinary.Linked.PriceLinked

@[expose] public section

/-!
# Recovering the linked answer from screened comparisons

Collect the prescribed root images once. Merge their cosets by
target component, then solve the projected top table. The limits
for this last table pass directly from the original input.
-/

namespace GI.Faithful.Linked.Input.Turns

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ}
    {t : Input d m s k n G Q} {A : Parts t.S.rows (Fin l)}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates}
    {T : Tables.Reduction r d} {p : Monomial} (R : t.Turns A F c T p)
    (f : ∀ y : F.Request c, y.val.Reply)

include R in
theorem bundled : (t.bundle A).Limits F c r p :=
  ⟨R.support, R.width, R.top, R.index⟩

abbrev matrixQuery := gather R.callBranch

def solve : Query (fun y : F.Request c => y.val.Reply) (Answer G) :=
  R.matrixQuery.bind fun M =>
    .charge (t.width^(16+r.operation))
      ((t.bundle A).recover T R.bundled (t.assembled A M))

theorem matrix_short : ShortRows (R.matrixQuery.run f) m := by
  intro i v
  rw [matrixQuery, gather_at]
  exact R.branch_short i v f

theorem joined_length (i v : Fin k) {z : GeneratorCoset G}
    (hz : t.joined A (R.matrixQuery.run f) i v = some z) : z.generators.length ≤ t.width^4 :=
  t.joined_length A _ i v (R.matrix_short f) hz

theorem matrix_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ R.matrixQuery.requests f, y.val.Good (f y)) :
    t.ExactBranches A (R.matrixQuery.run f) := by
  intro i v
  rw [matrixQuery, gather_at]
  exact R.branch_exact i v f ht hp fun _ h => hf _ (entry_requests _ f i v h)

theorem solve_short : Tables.Compact m (R.solve.run f) := by
  rw [solve, Query.run_bind, Query.run]
  exact recover_short _ _ _ _ _

theorem solve_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ R.solve.requests f, y.val.Good (f y)) :
    values (R.solve.run f) = t.solutions := by
  obtain ⟨L⟩ := R.linked
  rw [solve, Query.requests_bind, Query.requests] at hf
  rw [solve, Query.run_bind, Query.run, ← t.bundle_exact A]
  have he := R.matrix_exact f ht hp (fun _ h => hf _ (List.mem_append_left _ h))
  exact recover_exact _ T R.bundled _ f ht hp L.grouped_independent
    (t.assembled_exact _ _ he) (t.assembled_short A _) (fun _ h => hf _ (List.mem_append_right _ h))

theorem matrix_price (hd : 5 ≤ d) (hp : T.Priced) :
    R.matrixQuery.localCost f ≤ k^2 * (branchWork r p).eval (Scales.mk d).F j.measure ∧
    (R.matrixQuery.requests f).length ≤ k^2 * (walkCalls r p).eval (Scales.mk d).P j.measure := by
  constructor
  · rw [matrixQuery, gather, Query.localCost_bind, Query.localCost, Nat.add_zero,
      Tables.Collect.localCost, ← Tables.Layer.pairs_length]
    exact Query.map_sum_le _ _ _ fun x _ => (R.branch_priced x.1 x.2 f hd hp).1
  rw [matrixQuery, gather, Query.requests_bind, Query.requests, List.append_nil,
    Tables.Collect.requests, ← Tables.Layer.pairs_length]
  exact Query.flatMap_length_le _ _ _ fun x _ => (R.branch_priced x.1 x.2 f hd hp).2

theorem solve_priced (hd : 5 ≤ d) (hp : T.Priced) :
    R.solve.localCost f ≤ (linkedWork r p).eval (Scales.mk d).F j.measure ∧
    (R.solve.requests f).length ≤ (linkedCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hu, hv⟩ := R.matrix_price f hd hp
  obtain ⟨hw, hc⟩ := (t.bundle A).recover_priced T R.bundled
    (t.assembled A (R.matrixQuery.run f)) f hd hp
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have hk : k ≤ t.width := le_of_lt t.dimensions.2.2.1
  have ht := R.width.trans (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  rw [solve, Query.localCost_bind, Query.localCost, Query.requests_bind, List.length_append,
    Query.requests]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
    rw [Monomial.product_eval, Perfect.raise_eval]
    apply Nat.add_le_add (hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hk.trans ht) _)))
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
    rw [Perfect.raise_eval]
    exact Nat.add_le_add (Nat.pow_le_pow_left ht _) hw
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos hn)
  rw [Monomial.product_eval, Perfect.raise_eval]
  exact Nat.add_le_add (hv.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (hk.trans R.width) _))) hc

end GI.Faithful.Linked.Input.Turns
