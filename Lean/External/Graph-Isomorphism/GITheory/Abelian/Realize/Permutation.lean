module

public import GITheory.Group.Splitting.Orders
public import GITheory.Group.Composition
public import GITheory.Bound.Pass.LogSize
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
# Order budget for the action on positions

For d at least five, fourteen times the binary length of d! pays
for the generic primitive bound, with one position saved. A giant
primitive image has its alternating subgroup embedded in Sym(d).
The saved positions make the estimate additive through blocks.
-/

namespace GI.Abelian.Realize

open GI.Bound.CurrentTop GI.Splitting GI.Primitive GI.RightAction Equiv

variable {d : ℕ}

theorem eta_seven (hd : 5 ≤ d) : 7 ≤ eta d :=
  (by decide : 7 ≤ Nat.clog 2 (Nat.factorial 5)).trans
    ((Nat.clog_mono_right 2 (Nat.factorial_le hd)).trans (le_max_right _ _))

theorem section_order {G : Type} [Group G] [Finite G] (h : EmbedsSym d G) :
    Nat.card G ≤ 2 ^ eta d := by
  obtain ⟨p,hp⟩ := h
  apply (Nat.card_le_card_of_injective p hp).trans
  rw [Nat.card_perm,Nat.card_fin]
  exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem primitive_order {X : Type} [Finite X] (H : Subgroup (Perm X))
    (hd : 5 ≤ d) (hc : GammaHat d H) (hp : (action H).Primitive) :
    Nat.card H ≤ (2^(14 * eta d)) ^ (Nat.card X - 1) := by
  classical
  let := Fintype.ofFinite X
  have := hp.nontrivial
  have hη := eta_seven hd
  have hm : 98 ≤ 14 * eta d := by omega
  by_cases hs : Nat.card X < 98
  · apply H.card_le_card_group.trans
    rw [Nat.card_perm]
    refine (factorial_bound _).trans (Nat.pow_le_pow_left ?_ _)
    exact hs.le.trans ((by decide : 98 ≤ 2^7).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [← pow_mul]
  by_cases ha : alternatingGroup X ≤ H
  · have := alternatingGroup.isSimpleGroup (show 5 ≤ Nat.card X by omega)
    have hi := GammaHat.of_injective (Subgroup.inclusion ha) (Subgroup.inclusion_injective ha) hc
    have hb := section_order hi.simple
    apply H.card_le_card_group.trans
    rw [← two_mul_nat_card_alternatingGroup]
    apply (Nat.mul_le_mul_left 2 hb).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide)
      ((show eta d + 1 ≤ 14 * eta d by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hx := GI.Primitive.order hp ha
  rw [← Nat.card_eq_fintype_card (α := X)] at hx
  exact hx.trans (Nat.pow_le_pow_right (by decide) ((show 97 * Nat.card X ≤
    98 * (Nat.card X - 1) by omega).trans (Nat.mul_le_mul_right _ hm)))

theorem permutation_order {X : Type} [Finite X] (H : Subgroup (Perm X))
    (hd : 5 ≤ d) (hc : GammaHat d H) :
    Nat.card H ≤ (2^(14 * eta d)) ^ (Nat.card X - 1) := by
  classical
  cases subsingleton_or_nontrivial H with
  | inl hs =>
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩]
    exact Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
  | inr =>
    have hf : Function.Injective (action H).toPerm := by
      rw [toPerm_ofPerm]
      exact H.subtype_injective
    rcases (action H).primitive_or_partition (MonoidHom.id H) Function.surjective_id
        (by rw [MonoidHom.ker_eq_bot _ hf]; exact bot_le) with hp | ⟨r,hr,hb,ht⟩
    · exact primitive_order H hd hc hp
    have : Nonempty X := by
      by_contra! he
      exact hb (Setoid.ext (fun x _ => isEmptyElim x))
    let := Fintype.ofFinite (Quotient r)
    apply order_blocks hr hf
    · have := blocks_smaller hb
      let f := ((action H).onBlocks r hr).toPerm
      exact permutation_order (X := Quotient r) _ hd
        (GammaHat.of_surjective _ f.rangeRestrict_surjective hc)
    · intro i
      have := block_smaller ht i
      let f := (hr.onKernel i).toPerm
      exact permutation_order (X := Block i) _ hd
        (GammaHat.of_surjective _ f.rangeRestrict_surjective (hc.subgroup hr.kernel))
termination_by Nat.card X

end GI.Abelian.Realize
