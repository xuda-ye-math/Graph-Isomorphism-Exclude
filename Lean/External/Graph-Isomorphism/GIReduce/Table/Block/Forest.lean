module

public import GIReduce.Table.Block.Evaluate
public import GIReduce.Table.Orbit.Short

@[expose] public section

/-!
# Compatible tables with a short block tree on each orbit

Different orbits may have different trees. No bound on their cardinalities
is needed. The input to every initial compression is an actual cell of the
original table. The only extra data are the equivariant tree structures,
independent of entries and intersection replies.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)
    (t : Tables.Input G)

def Forest := ∀ i : Fin t.rows, Tree d (t.orbit R i).action

namespace Forest

theorem orbit_le (i : Fin t.rows) : (t.orbit R i).rows ≤ t.rows := by
  rw [t.orbit_rows]
  exact Fibers.points_le _ _ _

theorem initial_length (i : Fin t.rows) (j k : Fin (t.orbit R i).rows) {z : GeneratorCoset G}
    (h : (t.orbit R i).cell j k = some z) : z.generators.length ≤ t.measure R :=
  t.cell_length R _ _ z h

variable {R t} (trees : Forest R t) (r : Rates) (hd : 1 ≤ d)

def calls : Orbit.Family r R t := fun i =>
  (trees i).evaluate R r t (t.orbit R i).cell

def expand : One.Dialogue r R t := Orbit.combine hd (trees.calls r)

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem correct (h : Orbit.Valid f (trees.expand r hd)) :
    t.Good s ((trees.expand r hd).run f) := by
  apply Orbit.correct hd (trees.calls r) f _ h
  intro i hi
  exact ⟨(trees i).evaluate_exact R r t _ f (t.orbit R i).compatible hi,
    (trees i).evaluate_compact R r t _ f⟩

theorem priced : Orbit.Priced (trees.calls r) f (Tree.limits r.operation (t.measure R)) :=
  fun i => (trees i).evaluate_within R r t _ f (orbit_le R t i)

theorem count : ((trees.expand r hd).requests f).length ≤ t.rows * (t.measure R ^ 3 + 1) :=
  (Orbit.within hd _ f (trees.priced r f)).2.1

def prices (e : ℕ) : Prices := ⟨⟨0, 23 + e⟩, ⟨0, 5⟩, ⟨0, 13⟩⟩

def rates (e : ℕ) : Rates := ⟨prices e, ⟨0, 0⟩, e⟩

theorem within :
    Query.Within (fun q => q.val.measure R) f (trees.expand r hd)
      ((prices r.operation).limits (Scales.mk d) (t.measure R)) := by
  let N := t.measure R
  let e := r.operation
  have hn : 16 ≤ N := t.min_measure R
  have hN : 2 ≤ N := by omega
  have ht : t.rows ≤ N := by unfold N; have := t.header R; omega
  have hc : t.rows * (N ^ 3 + 1) ≤ N ^ 5 :=
    Size.mul (Size.one ht) (Size.add hN le_rfl (Nat.one_le_pow _ _ (by omega)))
  have hw : N ^ (16 + e) + (N ^ (19 + e) + N ^ (15 + e)) ≤ N ^ (19 + e + 2) :=
    Size.add hN (Nat.pow_le_pow_right (by omega) (by omega))
      (Size.add hN le_rfl (Nat.pow_le_pow_right (by omega) (by omega)))
  have hz := Size.mul (Size.one ht) hw
  have hu : N * N ^ e ≤ N ^ (1 + (19 + e + 2)) := by
    rw [Nat.pow_add, Nat.pow_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hm := Size.add hN hu hz
  rw [show 1 + (19 + e + 2) + 1 = 23 + e by omega] at hm
  simp only [prices, Prices.limits, Monomial.eval, Nat.pow_zero, Nat.one_mul]
  exact Charges.raise (Orbit.within hd _ f (trees.priced r f)) hm hc (max_le le_rfl le_rfl)

variable {p : Parameters} (S : Services p d) (e : ℕ)

def solve : Result (Answer G) :=
  Batch.execute (fun q : (rates e).Request R t => q.val.solve R S e) t.rows
    (trees.expand (rates e) hd)

theorem solve_correct (hc : S.Correct) : t.Good s (trees.solve hd S e).answer := by
  rw [solve, Batch.execute_answer]
  apply correct
  exact fun q _ => q.val.solve_correct R S e hc

theorem solve_cost (h : 5 ≤ d) (hc : S.Correct) (hp : S.Priced) :
    (trees.solve hd S e).tree.cost ≤
      ((rates e).tableWork p).eval (Scales.mk d).F (t.measure R) := by
  have ht := trees.within (rates e) hd
    (fun q => (q.val.solve R S e).answer)
  have he : prices (rates e).operation = (rates e).mixed := rfl
  rw [he] at ht
  rw [solve, Batch.execute_cost]
  exact Prices.total_work (show 2 ≤ d by omega) (le_trans (by decide) (t.min_measure R))
    ht _ (shortWork p e) (fun q _ => q.val.solve_cost R S e h hc hp)

end Forest

end GI.Tables
