module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLetters

@[expose] public section

/-!
# Bound the alternating order through its five-letter rank and the orbit table
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

open Movement

omit [Fintype (minima Q)] in
include hq h hw in
theorem simple_order [Finite Q] [Group.IsSolvable q.ker] (hr : RadicalFree Q) (i : Index P) :
    Nat.card (simpleType P i) ≤ 2^(r^2) := by
  have hm := Upper.orbit A hq hr (Nat.succ_pos _) (projected A t q h) hw i.1
  let u : simpleType P i → i.1.val :=
    fun x => (P i.1).equivalence.symm ((Simple.factorEquiv (P i.1).T i.2).symm x).val
  exact (Nat.card_le_card_of_injective u ((P i.1).equivalence.symm.injective.comp
    ((Simple.factor _ i.2).subtype_injective.comp (Simple.factorEquiv _ i.2).symm.injective))).trans hm

theorem letter_rank {m r : ℕ} (hm : 5 ≤ m)
    (ho : Nat.card (alternatingGroup (Fin m)) ≤ 2^(r^2)) :
    m ≤ 9*r^2 := by
  have := Five.simple
  have hh := (Nat.card_le_card_of_injective _ (Five.faithful m)).trans ho
  rw [Nat.card_fun,Nat.card_fin] at hh
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (show 2 ≤ Nat.card Five.Alt from Finite.one_lt_card) _).trans hh)
  omega

theorem letter_price {m r : ℕ} (hm : 5 ≤ m)
    (ho : Nat.card (alternatingGroup (Fin m)) ≤ 2^(r^2)) :
    Nat.clog 2 (Nat.card (alternatingGroup (Fin m))) ≤
      54 * Nat.clog 2 (r+2) * (m/5) := by
  let l := Nat.clog 2 (r+2)
  have hn : m ≤ 2^(6*l) := by
    calc
      m ≤ 9*r^2 := letter_rank hm ho
      _ ≤ (r+2)^6 := by
        rw [show 6 = 4 + 2 by decide,pow_add]
        exact Nat.mul_le_mul ((by decide : 9 ≤ 2^4).trans
          (Nat.pow_le_pow_left (by omega) 4)) (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ (2^l)^6 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
      _ = _ := by rw [← pow_mul,mul_comm]
  apply Nat.clog_le_of_le_pow
  refine (alternatingGroup (Fin m)).card_le_card_group.trans ?_
  rw [Nat.card_perm,Nat.card_fin]
  refine (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left hn _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left (6*l) (show m ≤ 9*(m/5) by omega)).trans_eq (by dsimp [l]; ring)

end Passive

end Mixed
end GI.LogSquared.Positions
end

