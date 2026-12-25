module

public import GITheory.Vector.Weights.Mass
public import GITheory.Vector.Source.Transitive.Minimum
public import GITheory.Group.Semisimple.Orders
public import GITheory.Group.Maps.Normal

@[expose] public section

/-!
# Local logarithmic weights from minimum permutation indices

A simple group of minimum index m embeds in the symmetric group
of degree m. Its automorphisms are determined by at most m² images,
so their order has binary logarithm at most m⁴. This elementary
estimate suffices after taking the binary length of that logarithm.
-/

namespace GI.Vector.Source

open GI.Primitive GI.Simple GI.Selection

noncomputable def width (S : Type) [Group S] :=
  max 1 (Nat.clog 2 (Nat.card (MulAut S)))

variable (S : Type) [Group S] [Finite S] [IsSimpleGroup S]

theorem width_bound : width S ≤ minIndex S ^ 4 := by
  obtain ⟨π,hπ⟩ := embeds_minIndex S
  have h := card_le_degree_pow (RightAction.ofPerm π) (by simpa using hπ)
  rw [Nat.card_fin,← pow_two] at h
  have hw := aut_square h
  rw [← pow_mul] at hw
  exact max_le (Nat.one_le_pow _ _ (by have := two_le_minIndex (T := S); omega))
    (Nat.clog_le_of_le_pow hw)

theorem width_cost {w : ℕ} (hw : w ≤ width S) :
    2 ^ height w ≤ minIndex S ^ 5 := by
  have h := two_le_minIndex (T := S)
  rw [height,pow_succ,pow_succ (minIndex S)]
  apply Nat.mul_le_mul _ h
  by_cases hz : w = 0
  · rw [hz,Nat.log_zero_right,pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  exact (Nat.pow_log_le_self 2 hz).trans (hw.trans (width_bound S))

variable {I : Type} [Fintype I] (T : I → Type) [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    {w : I → ℕ} (hw : ∀ i, w i ≤ width (T i))

include hw

theorem weight_product :
    2 ^ omegaSum w ≤ (∏ i, minIndex (T i)) ^ 5 := by
  rw [omegaSum,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow]
  exact Finset.prod_le_prod fun i _ => width_cost (T i) (hw i)

theorem weight_power {n k : ℕ} (h : ∏ i, minIndex (T i) ≤ n ^ k) :
    2 ^ omegaSum w ≤ n ^ (k*5) := by
  rw [pow_mul]
  exact (weight_product T hw).trans (Nat.pow_le_pow_left h _)

theorem weight_clog {n k : ℕ} (h : ∏ i, minIndex (T i) ≤ n ^ k) :
    omegaSum w ≤ k*5 * Nat.clog 2 n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm (k*5),pow_mul]
  exact (weight_power T hw h).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _)

theorem weight_log {n k : ℕ} (h : ∏ i, minIndex (T i) ≤ n ^ k) :
    omegaSum w ≤ k*10 * Nat.log 2 n := by
  have hn : n ≤ 2 ^ (2 * Nat.log 2 n) := by
    by_cases ha : 2 ≤ n
    · have h1 : 0 < Nat.log 2 n := Nat.log_pos (by decide) ha
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact le_trans (by omega : n ≤ 1) (Nat.one_le_pow _ _ (by decide))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  refine (weight_power T hw h).trans ((Nat.pow_le_pow_left hn _).trans_eq ?_)
  rw [← pow_mul,show 2 * Nat.log 2 n * (k * 5) = k * 10 * Nat.log 2 n by ring]

end GI.Vector.Source
