module

public import GITheory.LogSquared.Classical.PolarEmbedding
public import GITheory.Group.Height.Outer.Order.Abelian
public import GITheory.Group.Height.Outer.Order.Count

@[expose] public section

/-!
# Counting a marked plane in the full isometry group
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.Simple.OuterOrder
variable [Finite W] [Finite F]

local instance finiteAut : Finite (W ≃ₗ[F] W) :=
  Finite.of_injective (fun g : W ≃ₗ[F] W => g.toFun)
    (fun _ _ he => LinearEquiv.ext (congrFun he))

theorem full_size (P : Plane Q) :
    Nat.card (group Q) ≤ Nat.card W ^ 2 * Nat.card (group P.tail) := by
  let e : group (form P.tail) ≃* group Q :=
    ((transport P.coords).subgroupMap _).trans
      (MulEquiv.subgroupCongr (transport_group P.coords P.value))
  let f := Full.tailMap P.tail
  have hi : f.range.index ≤ Nat.card W ^ 2 := by
    have ht := index_labels f.range
      (fun a => (a.val (left F P.rest),a.val (right F P.rest))) (by
        intro a b he
        apply Full.fixed_block
        · change a.val.symm (b.val _) = _
          rw [← show a.val (left F P.rest) = b.val (left F P.rest) from congrArg Prod.fst he,
            a.val.symm_apply_apply]
        change a.val.symm (b.val _) = _
        rw [← show a.val (right F P.rest) = b.val (right F P.rest) from congrArg Prod.snd he,
          a.val.symm_apply_apply])
    rw [Nat.card_prod,Nat.card_congr P.coords.toEquiv,← pow_two] at ht
    exact ht
  rw [← Nat.card_congr e.toEquiv,← f.range.index_mul_card]
  exact Nat.mul_le_mul hi (Nat.card_le_card_of_surjective f.rangeRestrict
    f.rangeRestrict_surjective)

theorem derived_size (hq : Q.polarBilin.Nondegenerate) :
    Nat.card (group Q) ≤ Nat.card F ^ 36 * Nat.card (omegaGroup Q) := by
  have he : (commutator (group Q)).index ≤ Nat.card F ^ 36 := Full.abelianization hq
  have hc : Nat.card (commutator (group Q)) = Nat.card (omegaGroup Q) := by
    rw [← Subgroup.card_map_of_injective (group Q).subtype_injective,
      Subgroup.map_subtype_commutator]
  rw [← (commutator (group Q)).index_mul_card,hc]
  exact Nat.mul_le_mul_right _ he

omit [Finite W] [Finite F] in
theorem extend_injective (P : Plane Q) : Function.Injective (extend P) := by
  intro a b he
  apply Subtype.ext
  refine LinearEquiv.ext fun x => Subtype.ext ?_
  rw [← extend_rest,← extend_rest,he]

theorem card_step (P : Plane Q) {m : ℕ} (hm : finrank F W ≤ m) :
    Nat.card (group Q) ≤ Nat.card F ^ (2*m) * Nat.card (group P.tail) := by
  let _ := Module.Finite.of_finite (R := F) (M := W)
  have h := full_size P
  rw [natCard_eq_pow_finrank (K := F) (V := W),← pow_mul,mul_comm (finrank F W)] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.card_pos
    (Nat.mul_le_mul_left _ hm)))

end GI.LogSquared.Classical.Polar
