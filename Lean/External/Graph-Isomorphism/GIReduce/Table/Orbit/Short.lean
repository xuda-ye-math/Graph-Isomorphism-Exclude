module

public import GIReduce.Table.Orbit.Cost

@[expose] public section

/-!
# Solving compatible tables with small orbits

The total row count is unrestricted. The only row hypothesis is the
computed size of each separate orbit. Orbit matching and ordinary
intersection both pass through the same base. There are at most two
requests per original row including all repeated visits.
-/

namespace GI.Tables.Orbit

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G) (t : Tables.Input G)

def Short := ∀ i, (t.orbit R i).rows ≤ d

instance : Decidable (Short R t) :=
  inferInstanceAs (Decidable (∀ i, (t.orbit R i).rows ≤ d))

theorem short_of_rows (h : t.rows ≤ d) : Short R t := by
  intro i
  rw [t.orbit_rows]
  exact le_trans (Fibers.points_le R t.action i) h

variable (r : Rates) (hd : 1 ≤ d) (hs : Short R t)

def small : Family r R t := fun i => One.expand r R t (t.orbit R i) (hs i)

def expand : One.Dialogue r R t := combine hd (small R t r hs)

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem expand_correct (h : Valid f (expand R t r hd hs)) :
    t.Good s ((expand R t r hd hs).run f) := by
  apply correct hd (small R t r hs) f _ h
  exact fun i hi => One.correct r R t _ (hs i) f hi

theorem small_priced : Priced (small R t r hs) f
    (One.limits r.operation (t.measure R ^ 14)) := by
  intro i
  have hi := t.orbit_size R i
  exact Charges.raise (One.within r R t _ (hs i) f) (Nat.pow_le_pow_left hi _)
    le_rfl (Nat.pow_le_pow_left hi _)

def exponent (e : ℕ) := 14 * (15 + e)

def prices (e : ℕ) : Prices := ⟨⟨0, exponent e + 4⟩, ⟨0, 2⟩, ⟨0, 14 * 13⟩⟩

def rates (e : ℕ) : Rates := ⟨prices e, ⟨0, 0⟩, e⟩

theorem count : ((expand R t r hd hs).requests f).length ≤ t.rows * 2 :=
  (within hd _ f (small_priced R t r hs f)).2.1

theorem expand_within :
    Query.Within (fun q => q.val.measure R) f (expand R t r hd hs)
      ((prices r.operation).limits (Scales.mk d) (t.measure R)) := by
  let N := t.measure R
  let e := r.operation
  have hn : 16 ≤ N := t.min_measure R
  have hN : 2 ≤ N := by omega
  have ht : t.rows ≤ N := by unfold N; have := t.header R; omega
  have hc : t.rows * 2 ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht hN
  have hq : 13 ≤ 14 * 13 := by decide
  have he : 16 + e ≤ exponent e := by unfold exponent; omega
  have hw : N ^ (16 + e) + ((N ^ 14) ^ (15 + e) + N ^ (15 + e)) ≤ N ^ (exponent e + 2) := by
    rw [← Nat.pow_mul]
    exact Size.add hN (Nat.pow_le_pow_right (by omega) (by omega))
      (Size.add hN le_rfl (Nat.pow_le_pow_right (by omega) (by omega)))
  have hz := Size.mul (Size.one ht) hw
  have hu : N * N ^ e ≤ N ^ (1 + (exponent e + 2)) := by
    rw [Nat.pow_add, Nat.pow_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hb : max ((N ^ 14) ^ 13) (N ^ 13) ≤ N ^ (14 * 13) := by
    rw [← Nat.pow_mul]
    exact max_le le_rfl (Nat.pow_le_pow_right (by omega) hq)
  have hm := Size.add hN hu hz
  rw [show 1 + (exponent e + 2) + 1 = exponent e + 4 by omega] at hm
  simp only [prices, Prices.limits, Monomial.eval, Nat.pow_zero, Nat.one_mul]
  exact Charges.raise (within hd _ f (small_priced R t r hs f)) hm hc hb

variable {p : Parameters} (S : Services p d) (e : ℕ)

def solve : Result (Answer G) :=
  Batch.execute (fun q : (rates e).Request R t => q.val.solve R S e) t.rows
    (expand R t (rates e) hd hs)

theorem solve_correct (hc : S.Correct) : t.Good s (solve R t hd hs S e).answer := by
  rw [solve, Batch.execute_answer]
  apply expand_correct
  exact fun q _ => q.val.solve_correct R S e hc

theorem solve_cost (h : 5 ≤ d) (hc : S.Correct) (hp : S.Priced) :
    (solve R t hd hs S e).tree.cost ≤
      ((rates e).tableWork p).eval (Scales.mk d).F (t.measure R) := by
  have ht := expand_within R t (rates e) hd hs
    (fun q => (q.val.solve R S e).answer)
  have he : prices (rates e).operation = (rates e).mixed := rfl
  rw [he] at ht
  rw [solve, Batch.execute_cost]
  exact Prices.total_work (show 2 ≤ d by omega) (le_trans (by decide) (t.min_measure R))
    ht _ (shortWork p e) (fun q _ => q.val.solve_cost R S e h hc hp)

end GI.Tables.Orbit
