module

public import GITheory.Auxiliary.SingleExponential.Central.Positions
public import GITheory.Group.Height.Alternating
public import GITheory.Group.Height.Proper.Count

@[expose] public section

/-!
# Paying for the tensor basis by integral mass

The second block costs one additional bit per alternating factor.
Already the binary logarithm of the alternating order pays for all
these bits. The linear cap in the mass definition does as well.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Layer

variable {A : Type} [Group A] (L : Layer A)

open GI.Height

private theorem factorial {n : ℕ} (hn : 6 ≤ n) : 2 ^ (n+1) * 2 ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ' 2 (n+1),mul_assoc,Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem price : L.n + 1 ≤ mass L.T := by
  have hn := L.large
  rw [Alternating.mass_eq (show 5 ≤ L.n by omega) (MulEquiv.refl L.T),
    Alternating.massAt]
  apply le_min
  · apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (factorial (by omega))
  unfold altCost
  omega

theorem bits : Nat.card L.Basis = 2 ^ (Nat.card L.I * (L.n+1)) := by
  have hb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  rw [Basis,Nat.card_fun,Index,Nat.card_prod,Clifford.Bits,Nat.card_fun,hb,Nat.card_fin,
    ← pow_succ,← pow_mul,Nat.mul_comm]

variable [Finite A]

theorem budget : Nat.card L.I * (L.n+1) + mass L.K ≤ mass A := by
  rw [mass.quotient L.N,mass.congr L.complement.symm.QuotientMulEquiv,
    mass.congr L.e,mass.power]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ L.price) _

theorem dimension {R : Type} [Finite R] (hr : Nat.card R ≤ 2 ^ mass L.K) :
    Nat.card (L.Basis × R) ≤ 2 ^ mass A := by
  rw [Nat.card_prod,L.bits]
  apply (Nat.mul_le_mul_left _ hr).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) L.budget

end GI.Auxiliary.SingleExponential.Central.Layer
