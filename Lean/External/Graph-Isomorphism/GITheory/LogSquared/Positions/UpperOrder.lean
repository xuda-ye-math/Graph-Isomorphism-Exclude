module

public import GITheory.LogSquared.Positions.UpperAut

@[expose] public section

/-!
# The radical-free group order charged to its simple axes
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Upper
open RadicalFree
variable {Q : Type} [Group Q] (P : ∀ M : minima Q, Power M)

variable [Finite Q] [Fintype (minima Q)] (hr : RadicalFree Q)
include hr

theorem order (main : CFSG) {r : ℕ} (hn : ∀ M, Nat.card (P M).index ≤ r^2) :
    Nat.card Q ≤ 2^(2*Nat.clog 2 r * Fintype.card (Index P) + rate * ∑ i, weight P i) := by
  let g := fun M => Simple.conjugation (P M).equivalence
  let f : Q →* ∀ M, (g M).range := MonoidHom.pi (fun M => (g M).rangeRestrict)
  have hi : Injective f := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    exact mem_bot.mpr (hr.separate P x fun M =>
      congrArg Subtype.val (congrFun (MonoidHom.mem_ker.mp hx) M))
  refine (Nat.card_le_card_of_injective f hi).trans ?_
  rw [Nat.card_pi]
  have hs := Finset.prod_le_prod (s := Finset.univ) (fun M _ =>
    power (g M).range main (hn M))
  refine hs.trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum,← Nat.card_eq_fintype_card]
  unfold Index
  rw [Nat.card_sigma,Fintype.sum_sigma,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply congrArg (fun n : ℕ => 2^n)
  apply Finset.sum_congr rfl
  intro M _
  simp only [weight,simpleType]
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,← Nat.card_eq_fintype_card]
  ring

end Upper

end GI.LogSquared.Positions
end

