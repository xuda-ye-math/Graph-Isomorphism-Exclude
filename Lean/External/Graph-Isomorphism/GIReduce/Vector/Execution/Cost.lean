module

public import GITheory.Vector.Recursion.Letters
public import GITheory.Vector.Recursion.Bills
public import GIReduce.Vector.Execution.Transport

@[expose] public section

/-!
# Summing charges on auxiliary calls

A span request uses only its batch letters. A price of the form
A times the c-th power of the auxiliary scale therefore contributes
the same form at the original degree, times the request bound.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.FiniteAlgebra GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

omit [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G] in
theorem letters (i : z.p.Index) : Fintype.card (z.p.atRow i) ≤ letterFactor*W.s.d := by
  rw [Fintype.card_coe]
  apply letters_le W.s (le_trans (by decide) W.hd) W.scale
  exact (z.row_size (z.p.atRow_mem i)).trans (Nat.add_le_add_right
    (z.seed_spec.2.trans (Nat.mul_le_mul_left 2 (target_le (le_trans (by decide) W.hd) _))) _)

variable (aux : Auxiliary.Solver.{u,w} F) [Finite F] (ops : Operations.{u} P F)

abbrev Fee (G P : Type) (F : Type w) [Group G] [Field F]
    [Fintype P] [DecidableEq P] [DecidableEq F] (W : Plan ι t) :=
  ∀ x : State.{u} G P F W, x.Detailed → ℕ

def charge (fee : Fee.{u} G P F W) :=
  (executedTree e aux ops).total (fun x => ((x.logbook e aux ops).map (fee x)).sum) z

theorem charge_le (fee : Fee.{u} G P F W) {C : ℕ} (hf : ∀ x q, fee x q ≤ C)
    (hz : z.N.degree = W.D) :
    z.charge e aux ops fee ≤ 2^(totalFactor*z.scale)*C := by
  have h := (z.execute_bound e aux ops hz).2.2.2
  refine le_trans ?_ (Nat.mul_le_mul_right C h)
  exact Tree.total_le_scaled (executedTree e aux ops)
    (fun x => ((x.logbook e aux ops).map (fee x)).sum) (fun x => x.expense e aux ops) C (by
    intro x
    exact (sum_le_count (fee x) _ (hf x) (x.logbook e aux ops)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) z

def spanPrice (A b : ℕ) : z.Detailed → ℕ
  | ⟨⟨.inl ⟨i,_,.inl _⟩,_⟩,_⟩ => A * (Scales.mk (Fintype.card (z.p.atRow i))).F^b
  | _ => 0

omit [DecidableEq G] [Finite G] [Finite F] in
theorem spanPrice_le (A b : ℕ) (q : z.Detailed) :
    z.spanPrice A b q ≤ A * W.s.F^(letterFactor*6*b) := by
  rcases q with ⟨⟨⟨i,j,g|q|q|q⟩|q,h⟩,a⟩
  · rw [spanPrice,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (letter_price _ (z.letters i)) _)
  all_goals exact Nat.zero_le _

theorem span_charge (A b : ℕ) (hz : z.N.degree = W.D) :
    z.charge e aux ops (fun x => x.spanPrice A b) ≤
      2^(totalFactor*z.scale)*(A * W.s.F^(letterFactor*6*b)) :=
  z.charge_le e aux ops _ (fun x => x.spanPrice_le A b) hz

end State
end GI.Position.Batches.Mixed.Vector
