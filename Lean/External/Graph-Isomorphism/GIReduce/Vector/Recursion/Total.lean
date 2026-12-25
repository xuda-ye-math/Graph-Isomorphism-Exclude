module

public import GIReduce.Vector.Recursion.Trace

@[expose] public section

/-!
# Total executed requests in a weighted vector recursion

The bounds are uniform over all legal methods of answering the
questions. We count the occurrences in the actual transcripts, including
auxiliary calls and the final restoration. The bit cost of a reply is
a separate matter.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]
variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
variable (replies : ∀ x : State.{u} G P F W, x.Responses)

def nodes := (tree e replies).total (fun _ => 1) z
def requests (ops : Operations.{u} P F) :=
  (tree e replies).total (fun x => x.localCost e (replies x) ops) z

def factor := nodeFactor (branchFactor*payment)
def totalFactor := factor + workFactor vectorConstant

abbrev scale := omegaSum (z.N.width W.e) + W.s.d

omit [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G] in
theorem initial_bank (hz : z.N.degree = W.D) :
    (z.N.degree+1)*z.bank ≤ 2^(factor*z.scale) := by
  have h := mass_le (z.N.width W.e) W.s (le_trans (by decide) W.hd) z.widths.positive
    (fun x => (z.widths.bounded x).trans W.scale)
  have ho : W.D ≤ omegaSum (z.N.width W.e) := hz.ge.trans (omega_lower _)
  rw [hz]
  exact root_estimate z.potential_bound ho h

omit [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G] in
theorem initial_cost (hz : z.N.degree = W.D) :
    localLog W ≤ workFactor vectorConstant*z.scale :=
  work_exponent W.s (le_trans (by decide) W.hd) (hz.ge.trans (omega_lower _)) W.scale _

theorem weighted (w : State.{u} G P F W → ℕ) {C : ℕ} (hw : ∀ x, w x ≤ C)
    (hz : z.N.degree = W.D) :
    (tree e replies).total w z ≤ 2^(factor*z.scale)*C := by
  apply le_trans _ (Nat.mul_le_mul_right C (z.initial_bank hz))
  refine (tree e replies).bound w bank bank_pos ?_ hw z
  intro x
  dsimp only [tree]
  exact x.child_bank e (replies x)

theorem node_bound (hz : z.N.degree = W.D) :
    z.nodes e replies ≤ 2^(factor*z.scale) :=
  (z.weighted e replies (fun _ => 1) (fun _ => le_refl 1) hz).trans_eq (mul_one _)

theorem request_bound (ops : Operations.{u} P F) (hz : z.N.degree = W.D) :
    z.requests e replies ops ≤ 2^(totalFactor*z.scale) := by
  rw [totalFactor,add_mul,pow_add]
  exact (z.weighted e replies (fun x => x.localCost e (replies x) ops)
    (fun x => x.localCost_bound e (replies x) ops) hz).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (z.initial_cost hz)))

end State
end GI.Position.Batches.Mixed.Vector
