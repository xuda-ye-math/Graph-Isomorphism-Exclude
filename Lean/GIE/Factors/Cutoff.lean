module

public import GIE.Factors.Rule

@[expose] public section

/-! # The large alternative forces a nontrivial ambient degree -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
variable {T : Type} [Group T] {r : ℕ}
open GI.Tables GI.Tables.Fixed.Joint GI.RAM.First.Direct.Coordinate
variable {a : ℕ}

open GI.RAM.First
variable (h : ¬q.comm)

theorem seed_bound : (seed h).order ≤ q.b.factorial := by
  rw [(seed h).exact_order]
  have w : Nat.card (seed h).T ≤ Nat.card q.mainFactor :=
    Nat.card_le_card_of_injective _ (seed h).T.subtype_injective
  apply w.trans
  apply (Nat.card_le_card_of_surjective _ q.onto).trans
  apply (Nat.card_le_card_of_injective _ q.U.subtype_injective).trans
  apply (Nat.card_le_card_of_injective _ q.R.subtype_injective).trans
  rw [Nat.card_perm,Nat.card_fin]

theorem high_degree (v : ¬ (seed h).order ≤ q.scale ^ GI.Simple.sparseExponent a 0) :
    5 ≤ q.b := by
  by_contra! b
  apply v
  apply (seed_bound h).trans
  apply (Nat.factorial_le (show q.b ≤ 4 by omega)).trans
  have t : (4 : ℕ).factorial ≤ 2^5 := by decide
  exact t.trans ((Nat.pow_le_pow_left (Scales.two_le_P ⟨q.b⟩) _).trans
    (Nat.pow_le_pow_right (by exact lt_of_lt_of_le (by decide) (Scales.two_le_P ⟨q.b⟩))
      (by unfold GI.Simple.sparseExponent; omega)))

end GIE.Descent.Gap
