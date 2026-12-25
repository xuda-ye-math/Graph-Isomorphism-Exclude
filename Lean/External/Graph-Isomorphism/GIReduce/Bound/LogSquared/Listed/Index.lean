module

public import GIReduce.Bound.LogSquared.Listed.Single

@[expose] public section

/-!
# The log order after packing the wreath product

The permutation of the positions contributes at most q squared.
This estimate is for the quotient, independently of the order
of the permutation cover on which the next chain is computed.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)

open GI.LogSquaredBudget (domain coefficient sum product power)
variable {k j N M a b : ℕ}
variable (hd : 5 ≤ d)

theorem log_eq (J : TopBase d) (he : J.cyclicLifts = []) :
    J.logIndex = Nat.clog 2 (Nat.card J.cover.denote) := by
  rw [TopBase.logIndex,← Subgroup.index_eq_card,← TopBase.cyclicIndex_eq,J.empty_index he,
    TopBase.order_eq]

theorem log_single (he : t.J.cyclicLifts = []) :
    (single t hd).J.logIndex ≤ t.q * (t.J.logIndex + t.q) := by
  rw [log_eq _ rfl,log_eq _ he]
  apply Nat.clog_le_of_le_pow
  apply (card t).trans
  rw [Wreath.card,Nat.card_fin,Nat.mul_comm t.q,pow_mul,pow_add,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

theorem log_raised {m q x r : ℕ} (hm : 2 ≤ m) (hq : q ≤ m) (hx : x ≤ m^r) :
    q * (x + q) ≤ m^(r+3) := by
  have hp : 1 ≤ m^r := Nat.one_le_pow _ _ (by omega)
  have hy : x + q ≤ m^(r+2) := by
    rw [pow_succ,pow_succ]
    have h₁ := Nat.mul_le_mul_left (m^r) hm
    have h₂ := Nat.mul_le_mul_left (m^r*m) hm
    have h₃ := Nat.le_mul_of_pos_left m hp
    omega
  rw [pow_succ']
  exact Nat.mul_le_mul hq hy

theorem small (hs : SmallIndex j N t) (he : t.J.cyclicLifts = []) :
    SmallIndex (j+3) (N^195) (single t hd) := by
  refine ⟨(single_size t hd).trans (Nat.pow_le_pow_left hs.1 _),
    (log_single t hd he).trans (log_raised (by omega) (t.short.trans (by omega)) ?_)⟩
  exact hs.2.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.clog_mono_right _ (Nat.le_self_pow (by decide) _)) _) _)

end GI.LogSquared.Listed
