module

public import GIMachine.First.Stage.Program
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Bounding all traversal work by one polynomial

The scalar parameter covers the original data and the full dialogue
cost. Fixed powers cover the context and the new table. The exponent
for the cell procedure is supplied before considering an instance.
-/

namespace GI.RAM.First.Stage

open Formula

theorem power {f : ℕ → ℕ} (h : Poly f) (e : ℕ) : Poly (fun n => (f n)^e) := by
  induction e with
  | zero => simpa only [pow_zero] using Poly.const 1
  | succ e ih => simp only [pow_succ]; exact ih.mul h

theorem fee_poly {f g : ℕ → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun n => fee (f n) (g n)) :=
  (((hg.add (Poly.const 20)).mul hf).add (Poly.const 7))

def budget (E : Extract) (A b n : ℕ) :=
  work E ((n+16)^16) ((n+16)^14) (n+16) (A*n^b) (n^7) ((n+16)^14)

theorem budget_poly (E : Extract) (A b : ℕ) : Poly (budget E A b) := by
  have dim := Poly.input.add (Poly.const 16)
  have ctx := power dim 16
  have out := power dim 14
  have cell := (Poly.const A).mul (power Poly.input b)
  have size := power Poly.input 7
  have used := (Poly.const E.A).mul (power (ctx.add (Poly.const 1)) E.b)
  have start := (((((Poly.const 13).mul ctx).add used).add
    ((Poly.const 4).mul dim)).add ((Poly.const 5).mul out)).add (Poly.const 10)
  have each := (((((Poly.const 13).mul ctx).add ((Poly.const 26).mul dim)).add cell).add
    ((Poly.const 5).mul size)).add (Poly.const 18)
  have line := ((Poly.const 1).add (((Poly.const 13).mul dim).add (Poly.const 5))).add
    (fee_poly dim each)
  have last := ((((Poly.const 5).mul out).add ((Poly.const 2).mul dim)).add
    ((Poly.const 2).mul ctx)).add (Poly.const 5)
  exact ((Poly.const 1).add start).add (((Poly.const 1).add (fee_poly dim line)).add last)

theorem budget_bound (E : Extract) (A b : ℕ) :
    ∃ C e : ℕ, ∀ n, 1 ≤ n → budget E A b n ≤ C*n^e := by
  obtain ⟨c,e,price⟩ := budget_poly E A b
  refine ⟨c*2^e,e,fun n hn => (price n).trans ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem work_le (E : Extract) (A b : ℕ) {l h m n z : ℕ}
    (hl : l ≤ (n+16)^16) (hh : h ≤ (n+16)^14) (hm : m ≤ n+16) (hz : z ≤ (n+16)^14) :
    work E l h m (A*n^b) (n^7) z ≤ budget E A b n := by
  unfold budget work prepareFee gridFee rowFee entryFee fee restoreFee
  gcongr

end GI.RAM.First.Stage
