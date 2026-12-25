module

public import GITheory.LogSquared.Positions.MoveCharge

@[expose] public section

/-!
# Rank and total log index on an arbitrary finite linear action
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace LayerCharge
open GI.FiniteAlgebra Module RankLayer
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    {K M : Subgroup G} {a b c d : ℕ}

def rate := (2*exponent)^2*4*scale

theorem summed {J : Type} [Fintype J] {T : J → Type} [∀ j, Group (T j)]
    {n q : ℕ} (h : Profile T n exponent (scale*q)) :
    Fintype.card J ≤ exponent*n ∧ ∑ j, Movement.axisBits T j ≤ rate*(n*q) := by
  constructor
  · rw [mul_comm]
    exact (count h).trans (Nat.mul_le_mul_right _ (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le))
  cases isEmpty_or_nonempty J with
  | inl _ => simp
  | inr _ =>
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := J))
    rw [Finset.mul_sum]
    have he : ∀ j, Fintype.card J * Movement.axisBits T j ≤ rate*(n*q) := by
      intro j
      refine (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
        ((quadratic h j).trans_eq ?_)
      unfold rate
      ring
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    rwa [Finset.sum_const,smul_eq_mul,Finset.card_univ] at hs

variable (ρ : LinearRight E G V) [Finite E] [FiniteDimensional E V]
    (main : CFSG)
include main

theorem simple (hi : Test.Irreducible ρ) :
    LayerCharge ρ.vectors.toPerm.ker (exponent * finrank E V)
      (rate * (finrank E V * Nat.clog 2 (Nat.card E))) := by
  cases subsingleton_or_nontrivial V with
  | inl _ =>
    rw [show ρ.vectors.toPerm.ker = ⊤ from top_unique fun g _ =>
      (Test.ker_iff _ g).mpr (fun _ => Subsingleton.elim _ _)]
    exact trivial
  | inr _ =>
    have : Finite V := Module.finite_of_finite E
    intro J _ T _ _ _ _ p hp he
    obtain ⟨q,hq,_⟩ := Simple.descend_range (Test.matrix ρ) p hp ((Test.matrix_ker ρ).le.trans he)
    exact summed (joint main (Test.image_irreducible ρ hi) q hq)

theorem linear :
    LayerCharge ρ.vectors.toPerm.ker (exponent * finrank E V)
      (rate * (finrank E V * Nat.clog 2 (Nat.card E))) := by
  generalize he : finrank E V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hi : Test.Irreducible ρ
    · rw [← he]; exact simple ρ main hi
    unfold Test.Irreducible at hi
    push Not at hi
    obtain ⟨U,hU,hb,ht⟩ := hi
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hb
    have hpos : 0 < finrank E U := finrank_pos
    have hs := U.finrank_quotient_add_finrank
    have hn : n = finrank E U + finrank E (V ⧸ U) := by omega
    rw [hn,add_mul,mul_add,mul_add]
    refine combine (ih _ (he ▸ Submodule.finrank_lt ht : finrank E U < n)
      (Test.onSubspace ρ U hU) rfl) (ih (finrank E (V ⧸ U)) (by omega) (ρ.quotient U hU) rfl) ?_
    intro T _ _ _ _ p hp hk
    exact Test.survives ρ p U hU hp hk

end LayerCharge

end GI.LogSquared.Positions
end

