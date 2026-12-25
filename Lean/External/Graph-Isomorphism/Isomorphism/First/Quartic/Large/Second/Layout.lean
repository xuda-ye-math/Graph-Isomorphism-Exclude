module

public import Isomorphism.First.Quartic.Large.Second.Lengths

@[expose] public section

/-!
# Live registers at a short request

Slot 29+k holds the synchronous continuation. Slot 32+k carries an
unchanged copy of the short packet across the top projection. Both
slots are returned to their caller's values before the block exits.
-/

namespace GI.Quartic.Large.Whole

open GI.RAM
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Context Stores)
open GI.Graph.FirstPlans.Alternative.Promoted (held held_clean held_write)

variable {k d : ℕ} (a : Context k d) (n : ℕ) (v w u : Bits)

def extra (n : ℕ) (v w u : Bits) : Stores (Context k d) :=
  fun a => (held n v w a).set (32+k) u

theorem held_zero : (held n v w a).reg 0 = v := by
  rw [← held_write a n v w,State.set_here]

theorem held_saved : (held n v w a).reg (29+k) = w :=
  State.set_here _ (29+k) _

theorem held_free (i : ℕ) (hi : (1 ≤ i ∧ i ≤ 25) ∨ 32+k ≤ i) :
    (held n v w a).reg i = [] := by
  change (((((a.base.set 0 v).set 28 a.tail).set (31+k) (ones n)).set (29+k) w)).reg i = []
  rw [State.set_other _ (show i ≠ 29+k by omega),State.set_other _ (show i ≠ 31+k by omega),
    State.set_other _ (show i ≠ 28 by omega),State.set_other _ (show i ≠ 0 by omega)]
  exact a.ready.1.2 i (by omega)

theorem extra_zero : (extra n v w u a).reg 0 = v := by
  rw [extra,State.set_other _ (show 0 ≠ 32+k by omega),held_zero]

theorem extra_saved : (extra n v w u a).reg (29+k) = w := by
  rw [extra,State.set_other _ (show 29+k ≠ 32+k by omega),held_saved]

theorem extra_copy : (extra n v w u a).reg (32+k) = u := State.set_here ..

theorem extra_clean : (extra n v w u a).reg (buffer k).temp = [] := by
  rw [extra,State.set_other _ (show (buffer k).temp ≠ 32+k by change 30+k ≠ 32+k; omega)]
  exact held_clean a n v w

theorem extra_degree : (extra n v w u a).reg 26 = Codec.nat.put d := by
  change (((((a.base.set 0 v).set 28 a.tail).set (31+k) (ones n)).set (29+k) w).set
    (32+k) u).reg 26 = _
  rw [State.set_other _ (show 26 ≠ 32+k by omega),State.set_other _ (show 26 ≠ 29+k by omega),
    State.set_other _ (show 26 ≠ 31+k by omega),State.set_other _ (by decide : 26 ≠ 28),
    State.set_other _ (by decide : 26 ≠ 0)]
  exact a.ready.2

theorem extra_free (i : ℕ) (hi : (1 ≤ i ∧ i ≤ 25) ∨ 33+k ≤ i) :
    (extra n v w u a).reg i = [] := by
  rw [extra,State.set_other _ (show i ≠ 32+k by omega)]
  exact held_free a n v w i (by omega)

theorem held_slot (b : Bits) : (held n v w a).set 0 b = held n b w a := by
  rw [← held_write a n v w,State.set_set,held_write]

theorem held_update (b : Bits) : (held n v w a).set (29+k) b = held n v b a := by
  unfold held
  change ((State.set _ (29+k) w).set (29+k) b) = _
  rw [State.set_set]
  rfl

theorem extra_slot (b : Bits) : (extra n v w u a).set 0 b = extra n b w u a := by
  unfold extra
  rw [State.swap_set _ (by omega : 32+k ≠ 0),held_slot]

theorem extra_update (b : Bits) : (extra n v w u a).set (29+k) b = extra n v b u a := by
  unfold extra
  rw [State.swap_set _ (by omega : 32+k ≠ 29+k),held_update]

theorem clear_copy (k d : ℕ) (n : ℕ) (v w u : Bits) :
    Batch (clear (32+k)) (extra (k := k) (d := d) n v w u) (held n v w)
      (2*u.length + 1) := by
  intro a
  have he := clear_exec _ _ u (extra_copy a n v w u)
  rw [extra,State.set_set,State.set_eq _ (held_free a n v w _ (.inr le_rfl))] at he
  exact he.within

end GI.Quartic.Large.Whole
