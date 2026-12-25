module

public import GIReduce.Table.Payload

@[expose] public section

/-!
# From a table reduction and intersection services to paired generators

One table query is issued. Each cell accounts for an orbit search, a
stabilizer list and a representative lookup. Additional work covers
reading the input and writing the table and the compressed answer.
-/

namespace GI.Tables.Rates

open GI.Bound GI.Faithful

def preparation (r : Rates) : Monomial := ⟨0, 15 + r.operation⟩

def viaWork (r : Rates) (p : Parameters) :=
  r.preparation.plus ((r.tableWork p).substitute ⟨0, 14⟩)

end GI.Tables.Rates

namespace GI.Graph.Payload

open GI.Faithful GI.Tables GI.Bound

variable {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)

def prepareUnits : ℕ :=
  w.size + 3 * w.x ^ 2 + (w.table h).measure (w.base h) + (w.p + w.x) ^ 2

theorem prepare_bound : w.prepareUnits h ≤ w.size ^ 15 := by
  have hn := w.min_size
  have hg := w.size_inputs
  have ht := w.table_size h
  have hx := Nat.pow_le_pow_left (show w.x ≤ w.size by omega) 2
  have hu := Nat.pow_le_pow_left (show w.p + w.x ≤ w.size by omega) 2
  have hm := Nat.le_self_pow (by decide : 14 ≠ 0) w.size
  have hl := Nat.pow_le_pow_right (by omega : 0 < w.size) (by decide : 2 ≤ 14)
  have hv := Nat.mul_le_mul_left (w.size ^ 14) hn
  rw [prepareUnits, Nat.pow_succ _ 14]
  omega

variable {r : Rates} {p : Parameters} (T : Reduction r d) (S : Services p d)

def viaTables : List (PermPair w.p w.x) × ℕ :=
  let result := T.solve S (w.base h) (w.table h)
  (w.ambient result.answer, w.prepareUnits h * w.size ^ r.operation + result.tree.cost)

theorem viaTables_exact (ht : T.Correct) (hc : S.Correct) :
    listGroup (w.viaTables h T S).1 = w.answer :=
  w.ambient_exact h (T.solve_correct S (w.base h) (w.table h) ht hc)

theorem viaTables_length (ht : T.Correct) (hc : S.Correct) :
    (w.viaTables h T S).1.length ≤ (w.p + w.x) ^ 2 :=
  w.ambient_length h (T.solve_correct S (w.base h) (w.table h) ht hc)

theorem viaTables_cost (hd : 5 ≤ d) (ht : T.Priced) (hc : S.Correct) (hp : S.Priced) :
    (w.viaTables h T S).2 ≤ (r.viaWork p).eval (Scales.mk d).F w.size := by
  let sc := Scales.mk d
  have hn : 2 ≤ w.size := le_trans (by decide) w.min_size
  apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hn)
  apply Nat.add_le_add
  · change _ ≤ sc.F ^ 0 * w.size ^ (15 + r.operation)
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (w.prepare_bound h)
  · apply le_trans (T.solve_cost S (w.base h) (w.table h) hd ht hc hp)
    rw [Monomial.substitute_eval]
    apply Monomial.mono_size
    change _ ≤ sc.F ^ 0 * w.size ^ 14
    rw [Nat.pow_zero, Nat.one_mul]
    exact w.table_size h

theorem raw_size : w.size ≤ (w.encode.length + 2) ^ 4 := by
  have he (n : ℕ) : (n + 2) ^ 4 = (16 + n) + (n ^ 4 + 8 * n ^ 3 + 24 * n ^ 2 + 31 * n) := by
    ring
  rw [he]
  exact Nat.le_add_right _ _

theorem to_budget {a : Monomial} {cost : ℕ} (hc : cost ≤ a.eval (Scales.mk d).F w.size) :
    cost ≤ Budget 1 a.param (4 * a.size) w.encode.length d := by
  rw [budget_eq_eval]
  apply le_trans hc
  change _ ≤ (Scales.mk d).F ^ a.param * (w.encode.length + 2) ^ (4 * a.size)
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w.raw_size _)

theorem viaTables_budget (hd : 5 ≤ d) (ht : T.Priced) (hc : S.Correct) (hp : S.Priced) :
    (w.viaTables h T S).2 ≤
      Budget 1 (r.viaWork p).param (4 * (r.viaWork p).size) w.encode.length d :=
  w.to_budget (w.viaTables_cost h T S hd ht hc hp)

end GI.Graph.Payload
