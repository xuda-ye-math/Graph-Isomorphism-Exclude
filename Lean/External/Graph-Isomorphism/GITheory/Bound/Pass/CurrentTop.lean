module

public import GITheory.Bound.Pass.LogSize
public import GITheory.Bound.Pass.Degree

@[expose] public section

/-!
# I2. Contributions to a current top

A preliminary task attached to a vector node can add the primitive action.
A long chain of vector children cannot repeat this addition. The last
kernel is charged separately, either by its whole order or by its index
after removal of the supplied cyclic subgroup.
-/

namespace GI.Bound.CurrentTop

open GI.Tasks

variable {p : Monomial} {d N k l m : ℕ} {x y : Label} {t : TaskTree}

/-- One unit of credit for the possible V to R attachment. -/
noncomputable def credit (x : Label) := x.rank + if x.kind = .vector then 1 else 0

theorem credit_le (h : y.Step x) : credit y ≤ credit x := by
  have hr := Label.step_rank h
  unfold credit
  unfold Label.counted at hr
  split_ifs at * <;> omega

theorem credit_lt (h : y.Step x) (hy : y.kind = .preliminary) :
    credit y + 1 ≤ credit x := by
  have hr := Label.step_rank h
  unfold credit
  unfold Label.counted at hr
  rw [hy]
  split_ifs at * <;> omega

inductive Edge (p : Monomial) (d N : ℕ) (x y : Label) (l m : ℕ) : Prop where
  | restrict (step : y.Step x) (order : m ≤ l)
  | attach (step : y.Step x) (source : x.kind = .vector) (target : y.kind = .preliminary)
      (b : ℕ) (domain : b ≤ p.eval (Scales.mk d).P N)
      (order : m ≤ l + 32 * eta d * Nat.clog 2 b)
  | attachWide (step : y.Step x) (source : x.kind = .vector) (target : y.kind = .preliminary)
      (b : ℕ) (domain : b ≤ p.eval (Scales.mk d).P N)
      (order : m ≤ l + allowance d b)

theorem edge_bound (h : Edge p d N x y l m) :
    m + credit y * increment p d N ≤ l + credit x * increment p d N := by
  cases h with
  | restrict step order => exact Nat.add_le_add order (Nat.mul_le_mul_right _ (credit_le step))
  | attach step _ target b domain order =>
    have hr := Nat.mul_le_mul_right (increment p d N) (credit_lt step target)
    rw [Nat.succ_mul] at hr
    have hb := primitive_bound domain
    omega
  | attachWide step _ target b domain order =>
    have hr := Nat.mul_le_mul_right (increment p d N) (credit_lt step target)
    rw [Nat.succ_mul] at hr
    have hb := allowance_bound domain
    omega

inductive Trace (p : Monomial) (d N : ℕ) : Label → ℕ → Label → ℕ → Prop where
  | start (x : Label) (l : ℕ) : Trace p d N x l x l
  | extend {x y z : Label} {k l m : ℕ} :
      Trace p d N x k y l → Edge p d N y z l m → Trace p d N x k z m

theorem trace_bound (h : Trace p d N x k y l) :
    l + credit y * increment p d N ≤ k + credit x * increment p d N := by
  induction h with
  | start => exact le_rfl
  | extend _ he ih => exact le_trans (edge_bound he) ih

theorem add_terminal (h : Trace p d N t.label k y l) (ht : Initial t N) :
    l + increment p d N ≤ k + parameter d N ^ exponent p := by
  have hx : credit t.label ≤ 2 ^ 63 * Nat.log 2 N := by
    have hr := ht.rank
    unfold credit
    split <;> omega
  have h₁ := total_bound (p := p) (d := d) hx
  rw [Nat.succ_mul] at h₁
  have h₂ := trace_bound h
  omega

theorem order_bound (h : Trace p d N t.label k y l) (ht : Initial t N) {M : ℕ}
    (terminal : m ≤ l + M) :
    m ≤ k + parameter d N ^ exponent p + M := by
  have he := add_terminal h ht
  omega

theorem index_bound_wide (h : Trace p d N t.label 0 y l) (ht : Initial t N) {u : ℕ}
    (hu : u + 1 ≤ p.eval (Scales.mk d).P N)
    (terminal : m ≤ l + allowance d (u + 1)) :
    m ≤ parameter d N ^ exponent p := by
  have he := add_terminal h ht
  have hl := allowance_bound hu
  omega

theorem index_bound (h : Trace p d N t.label 0 y l) (ht : Initial t N) {u : ℕ}
    (hu : u + 1 ≤ p.eval (Scales.mk d).P N)
    (terminal : m ≤ l + 64 * eta d * Nat.clog 2 (u + 1)) :
    m ≤ parameter d N ^ exponent p := by
  have he := add_terminal h ht
  have hl := increment_bound hu
  omega

end GI.Bound.CurrentTop
