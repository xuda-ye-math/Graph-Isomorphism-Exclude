module

public import GIReduce.LogSquared.Positions.TreePassiveOuter

@[expose] public section

/-!
# Cancel the order of the full socle before estimating the index of its preimage
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup
variable {G I : Type} [Group G] [Fintype I] (A : Named G I) (N : Subgroup G) (t : ℕ)
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {Q : Type} [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]

variable [Finite Q] (hr : RadicalFree Q) {r : ℕ}
    (hn : ∀ M, Nat.card (P M).index ≤ r^2)

include hn hr in
theorem socle_order (main : CFSG) :
    Nat.card Q ≤ ∏ i : Index P,
      2^(overhead r (Simple.minIndex (simpleType P i))) * Nat.card (simpleType P i) := by
  let g := fun M => Simple.conjugation (P M).equivalence
  let f : Q →* ∀ M, (g M).range := MonoidHom.pi (fun M => (g M).rangeRestrict)
  have hi : Injective f := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    exact mem_bot.mpr (hr.separate P x fun M =>
      congrArg Subtype.val (congrFun (MonoidHom.mem_ker.mp hx) M))
  refine (Nat.card_le_card_of_injective f hi).trans ?_
  unfold Index
  rw [Nat.card_pi,Fintype.prod_sigma]
  apply Finset.prod_le_prod
  intro M _
  change Nat.card (g M).range ≤ ∏ _ : (P M).index,
    2^(overhead r (Simple.minIndex (P M).T)) * Nat.card (P M).T
  rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,mul_pow,← pow_mul]
  exact power (g M).range main (hn M)

include hn hr hq in
theorem socle_index (main : CFSG) :
    (layer q P).index ≤ 2^(2*Nat.clog 2 r * Fintype.card (Index P) +
      CFSG.Scale.outerPower * ∑ i, Movement.axisBits (simpleType P) i) := by
  rw [layer,index_comap_of_surjective _ hq]
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := (Upper.system P).product.range))
  rw [card_mul_index,← Nat.card_congr (MonoidHom.ofInjective (Upper.faithful P)).toEquiv,
    Nat.card_pi,mul_comm]
  refine (socle_order P hr hn main).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  simp only [overhead,Movement.axisBits,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,← Finset.mul_sum,mul_comm (Fintype.card (Index P))]

end Passive

end Mixed
end GI.LogSquared.Positions
end

