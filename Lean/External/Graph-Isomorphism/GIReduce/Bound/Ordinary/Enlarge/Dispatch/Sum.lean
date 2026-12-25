module

public import GIReduce.Bound.Ordinary.Enlarge.Dispatch.Rows

@[expose] public section

/-!
# Counting only the calls actually reached

A nonnegative overhead is paid at every attempted restoration.
Active callbacks retain their original order and multiplicity.
The bound is additive in their individual prices.
-/

namespace GI.Faithful.Ordinary.Frame.Stage

open GI.Simple GI.Bound GI.Height GI.Faithful.Linked

variable {d a : ℕ} {j : Internal d} {F : Frame j} {b : Bool} (s : F.Stage b)
    (w : GeneratorCoset (j.cover.group × j.cover.group)) (ord : ExceptionalOrder.{0} d a)

variable (hd : 5 ≤ d) {r : Tables.Rates} {c : Rules}
    (T : Tables.Reduction r d) (U : Resources a r c j)

variable (recursiveCalls : ∀ q : s.Child w hd,
      Query (fun y : F.Request c => y.val.Reply) q.val.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

theorem filter_sum {X Y : Type} (l : List X) (select : X → Option Y) (cost : X → ℕ)
    (base : ℕ) (price : Y → ℕ) (bound : ℕ) (hl : l.length ≤ bound)
    (h : ∀ x, cost x ≤ base + (select x).elim 0 price) :
    (l.map cost).sum ≤ bound * base + ((l.filterMap select).map price).sum := by
  suffices (l.map cost).sum ≤ l.length * base + ((l.filterMap select).map price).sum from
    this.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
  clear hl
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,List.filterMap_cons]
    cases he : select x <;> simp only [he,Option.elim,List.map_cons,List.sum_cons] at hx ⊢ <;> omega

theorem handle_price (q : s.Ticket w) :
    (s.handle w ord hd U recursiveCalls q).localCost f ≤
      (exitWork a r.operation).eval (Scales.mk d).F j.measure +
        (s.activeChild w hd q).elim 0 (fun v => (recursiveCalls v).localCost f) ∧
    ((s.handle w ord hd U recursiveCalls q).requests f).length ≤
      1 + (s.activeChild w hd q).elim 0 (fun v => ((recursiveCalls v).requests f).length) := by
  have hg (h : ¬ q.frame.Reached hd) :
      (recursiveCalls ⟨q,h⟩).localCost f ≤
        (s.activeChild w hd q).elim 0 (fun v => (recursiveCalls v).localCost f) ∧
      ((recursiveCalls ⟨q,h⟩).requests f).length ≤
        (s.activeChild w hd q).elim 0 (fun v => ((recursiveCalls v).requests f).length) := by
    rw [activeChild,dite_eq_right h]
    exact ⟨le_rfl,le_rfl⟩
  obtain ⟨hl,hc⟩ := F.exit_priced q.frame hd r.operation (s.child_controls w q).1
    (s.child_bits w ord U q) (fun h => recursiveCalls ⟨q,h⟩) f hg
  exact ⟨hl.trans (Nat.add_le_add_right (s.child_work w ord hd r.operation q) _),hc⟩

theorem rows_sum (hp : T.Priced) :
    (s.rowsQuery w ord hd T U recursiveCalls).localCost f ≤
      4 * fee j a r.operation + (Paired.work r (inputPower a)).eval (Scales.mk d).F j.measure +
        2 * (exitWork a r.operation).eval (Scales.mk d).F j.measure +
        ((s.callbacks w ord hd T U recursiveCalls f).map (fun q => (recursiveCalls q).localCost f)).sum ∧
    ((s.rowsQuery w ord hd T U recursiveCalls).requests f).length ≤
      (Input.linkedCalls r (inputPower a)).eval (Scales.mk d).P j.measure + 2 +
        ((s.callbacks w ord hd T U recursiveCalls f).map (fun q => ((recursiveCalls q).requests f).length)).sum := by
  have hl := s.descendants_length w ord T U.toSupply (s.handle w ord hd U recursiveCalls) f
  obtain ⟨hw,hc⟩ := s.compareRows_price w ord T U.toSupply f hd hp
  constructor
  · apply (s.intersect_cost w ord T U.toSupply (s.handle w ord hd U recursiveCalls) f).trans
    rw [Nat.add_assoc (_ + _)]
    exact Nat.add_le_add (Nat.add_le_add_left hw _)
      (filter_sum _ (s.activeChild w hd) _ _ _ _ hl
        (fun q => (s.handle_price w ord hd U recursiveCalls f q).1))
  rw [rowsQuery,s.intersect_requests,List.length_append,List.length_flatMap,Nat.add_assoc]
  apply Nat.add_le_add hc
  have h := filter_sum _ (s.activeChild w hd) _ 1 _ _ hl
    (fun q => (s.handle_price w ord hd U recursiveCalls f q).2)
  rw [Nat.mul_one] at h
  exact h

end GI.Faithful.Ordinary.Frame.Stage
