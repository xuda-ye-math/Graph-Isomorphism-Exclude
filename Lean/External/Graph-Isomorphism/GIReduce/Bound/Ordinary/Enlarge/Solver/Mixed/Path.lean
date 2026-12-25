module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Edge

@[expose] public section

/-!
# A single size account across returns

The initial amount pays for every remaining rank and attachment.
Neither a vector transfer nor a return to the ordinary solver
opens a new account.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

variable {A : ℕ} {x y z : State}

def State.allowance (x : State) (A : ℕ) := (2^GI.CFSG.Scale.mixedBits)^x.tokens * x.cost A

theorem State.funded (x : State) (A : ℕ) : x.cost A ≤ x.allowance A :=
  Nat.le_mul_of_pos_left _ (pow_pos (Nat.pow_pos (by decide)) _)

theorem Edge.allowance (h : Edge d A x y) (hA : 0 < A) :
    y.allowance A ≤ x.allowance A := by
  rcases h.change with h0 | ⟨hs,hg⟩
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (tokens_le h.step)) (h0.cost A)
  apply (Nat.mul_le_mul_left _ (hg.cost hA)).trans
  rw [← Nat.mul_assoc,← Nat.pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hs)

inductive Path (d A : ℕ) (x : State) : State → Prop where
  | start : Path d A x x
  | extend {y z : State} : Path d A x y → Edge d A y z → Path d A x z

namespace Path

theorem append (h : Path d A x y) (k : Path d A y z) : Path d A x z := by
  induction k with
  | start => exact h
  | extend _ e ih => exact .extend ih e

theorem ordinary {v : Internal d} {G : Frame v} {n : ℕ}
    (h : Path d A x (Mixed.ordinary F)) (k : F.OrdinaryPath a G n)
    (he : (Scales.mk d).P ^ sparseExponent a 0 ≤ A) : Path d A x (Mixed.ordinary G) := by
  induction k with
  | root => exact h
  | next _ e ih => exact .extend ih (.ordinary_step e he)

variable (h : Path d A x y)
include h

theorem localOrder : y.localLog ≤ x.localLog := by
  induction h with
  | start => exact le_rfl
  | extend _ e ih => exact e.localOrder.trans ih

theorem allowance (hA : 0 < A) : y.allowance A ≤ x.allowance A := by
  induction h with
  | start => exact le_rfl
  | extend _ e ih => exact (e.allowance hA).trans ih

theorem cost (hA : 0 < A) : y.cost A ≤ x.allowance A :=
  (y.funded A).trans (h.allowance hA)

theorem trace {N : ℕ} (hA : 0 < A) (hc : x.allowance A ≤ p.eval (Scales.mk d).P N) :
    CurrentTop.Trace p d N x.label x.topLog y.label y.topLog := by
  induction h with
  | start => exact .start _ _
  | extend h e ih => exact .extend ih (e.current ((h.cost hA).trans hc))

end Path

end Mixed

end GI.Faithful.Ordinary.Frame
