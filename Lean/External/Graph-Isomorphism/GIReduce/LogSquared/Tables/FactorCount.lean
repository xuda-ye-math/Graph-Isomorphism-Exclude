module

public import GIReduce.LogSquared.Tables.Factor
public import GITheory.FPT.Outer
public import GITheory.Group.Primitive.Quartic.Order

@[expose] public section

/-!
# Charging the outer labels to the original row degree

Conjugation on a transitive normal subgroup has a semiregular kernel.
The classification bound on the outer automorphism group is used only
in the analysis, not in the construction of the coset list.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) (hg : GammaHat d L) (rels : List G) (hr : listGroup rels = μ.ker)
variable (ρ : RightAction G (Fin n)) (N : Node ρ.toPerm.range)
variable {E : ℕ} (hf : μ.ker ≤ ρ.toPerm.ker)
    (i : Fin n) (ht : (onRows ρ N).Transitive)
    (C : Refinement (onRows ρ N) i B E)
variable [N.group.Normal] [IsSimpleGroup N.group] [Group.IsPerfect N.group] (main : CFSG)

omit [N.group.Normal] [IsSimpleGroup N.group] [Group.IsPerfect N.group] in
theorem faithful_rows : Function.Injective (onRows ρ N).toPerm := by
  rw [onRows,RightAction.toPerm_ofPerm]
  exact ρ.toPerm.range.subtype_injective.comp N.group.subtype_injective

include i ht main in
theorem labels_bound : N.group.index ≤ n^(CFSG.Scale.outerPower+1) := by
  have hfaith : Function.Injective (RightAction.ofPerm ρ.toPerm.range.subtype).toPerm := by
    rw [RightAction.toPerm_ofPerm]
    exact ρ.toPerm.range.subtype_injective
  have htrans : ((RightAction.ofPerm ρ.toPerm.range.subtype).comap N.group.subtype).Transitive := ht
  have ho := GI.Quartic.transitive_order hfaith htrans i (MulEquiv.refl N.group)
  rw [Nat.card_fin] at ho
  have hi : Nat.card (Simple.inner N.group) ≤ Nat.card N.group :=
    Nat.card_le_card_of_surjective _ (MulAut.conj (G := N.group)).rangeRestrict_surjective
  have he := main.factors.outer_order N.group n ⟨_,faithful_rows ρ N⟩
  have ha : Nat.card (MulAut N.group) ≤ n^CFSG.Scale.outerPower * Nat.card N.group := by
    rw [← (Simple.inner N.group).index_mul_card]
    exact Nat.mul_le_mul he hi
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := N.group))
  rw [N.group.index_mul_card,pow_succ,Nat.mul_right_comm]
  exact ho.trans (Nat.mul_le_mul_right _ ((Subgroup.card_le_card_group _).trans ha))

include i ht main in
theorem image_bound : Nat.card ρ.toPerm.range ≤ n^(CFSG.Scale.outerPower+1) * Nat.card N.group := by
  rw [← N.group.index_mul_card]
  exact Nat.mul_le_mul_right _ (labels_bound ρ N i ht main)

end GI.LogSquared.Star
