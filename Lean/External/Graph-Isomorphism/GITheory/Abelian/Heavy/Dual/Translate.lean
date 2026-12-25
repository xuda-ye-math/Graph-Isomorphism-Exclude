module

public import GITheory.Group.Linear.Radical.Order

@[expose] public section

/-!
# Orders on translates of a simple summand

For a normal subgroup R of an irreducible linear group H, choose one
simple R-submodule U. Every proper R-submodule has a disjoint translate
of U. On every translate, the action of a subgroup A of R normal in H
has the same image order. We use one decomposition for all such A.
-/

namespace GI.Abelian.Heavy.Dual

open GI.Linear GI.Linear.Radical Subgroup

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {H : Subgroup (V ≃ₗ[F] V)} {R A : Subgroup H} {W U : Submodule F V}

theorem stable_of_le (hw : Stable R W) (ha : A ≤ R) : Stable A W :=
  fun _ _ g => hw () (Finset.mem_univ _) (inclusion ha g)

theorem escape [R.Normal] (hi : Irreducible H.subtype)
    (hu : Minimal (· ∈ irreps R) U) (hw : Stable R W) (hne : W ≠ ⊤) :
    ∃ g : H, ¬ U.map g.val.toLinearMap ≤ W ∧ Disjoint W (U.map g.val.toLinearMap) := by
  have he : ∃ g : H, ¬ U.map g.val.toLinearMap ≤ W := by
    by_contra! hall
    let T := ⨅ g : H, W.comap g.val.toLinearMap
    have hU : U ≤ T := le_iInf (fun g => Submodule.map_le_iff_le_comap.mp (hall g))
    have ht : T = ⊤ := by
      apply (hi.invariant T ?_).resolve_left (fun hb => hu.prop.2 (bot_unique (hU.trans hb.le)))
      intro g x hx
      exact (Submodule.mem_iInf _).mpr (fun k => (Submodule.mem_iInf _).mp hx (k*g))
    exact hne (top_unique (ht.ge.trans
      (show T ≤ W from fun _ hx => (Submodule.mem_iInf _).mp hx 1)))
  obtain ⟨g,hg⟩ := he
  have hm := minimal_image hu g
  refine ⟨g,hg,disjoint_iff.mpr ?_⟩
  by_contra h
  exact hg ((hm.2 ⟨stable_inf hw hm.prop.1,h⟩ inf_le_right).trans inf_le_left)

/-- The order of the image of A on an invariant subspace. -/
noncomputable def order (hu : Stable A U) : ℕ := (hu.restrict ()).ker.index

theorem order_translate [A.Normal] (hu : Stable A U) (g : H) :
    order (stable_image hu g) = order hu := by
  let α : MulAut A := MulAut.conjNormal g⁻¹
  have he : ((stable_image hu g).restrict ()).ker =
      (hu.restrict ()).ker.comap α.toMonoidHom := by
    ext a
    rw [mem_comap,fixes,fixes]
    have h (x : V) : g.val ((α a).val.val x) = a.val.val (g.val x) := by
      change g.val ((g⁻¹ * a.val * g⁻¹⁻¹).val x) = _
      rw [inv_inv,← mul_apply_eq_comp,← Subgroup.coe_mul,← mul_assoc,← mul_assoc,
        mul_inv_cancel,one_mul]
      rfl
    constructor
    · intro ha x hx
      exact g.val.injective ((h x).trans (ha _ ⟨x,hx,rfl⟩))
    rintro ha _ ⟨x,hx,rfl⟩
    exact (h x).symm.trans (congrArg g.val (ha x hx))
  unfold order
  rw [he,index_comap_of_surjective (f := α.toMonoidHom) _ α.surjective]

theorem order_sup [Finite V] (hw : Stable A W) (hu : Stable A U) :
    order (stable_sup hw hu) ≤ order hw * order hu := by
  have he : ((stable_sup hw hu).restrict ()).ker =
      (hw.restrict ()).ker ⊓ (hu.restrict ()).ker := by
    ext g
    rw [mem_inf,fixes,fixes,fixes]
    refine ⟨fun h => ⟨fun _ hx => h _ (Submodule.mem_sup_left hx),
      fun _ hx => h _ (Submodule.mem_sup_right hx)⟩,?_⟩
    intro h x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,h.1 _ hy,h.2 _ hz]
  unfold order
  rw [he]
  exact index_inf_le

theorem order_top (ht : Stable A (⊤ : Submodule F V)) : order ht = Nat.card A := by
  have hf : (ht.restrict ()).ker = ⊥ := by
    apply bot_unique
    intro g hg
    exact mem_bot.mpr (Subtype.ext (Subtype.ext
      (LinearEquiv.ext fun x => (fixes ht g).mp hg x Submodule.mem_top)))
  rw [order,hf,index_bot]

theorem card_sup [Finite F] [Finite V] (hd : Disjoint W U) :
    Nat.card (W ⊔ U : Submodule F V) = Nat.card W * Nat.card U := by
  have hf := W.finrank_sup_add_finrank_inf_eq U
  rw [hd.eq_bot,finrank_bot,Nat.add_zero] at hf
  rw [Module.natCard_eq_pow_finrank (K := F) (V := ↥(W ⊔ U)),
    Module.natCard_eq_pow_finrank (K := F) (V := W),
    Module.natCard_eq_pow_finrank (K := F) (V := U),hf,pow_add]

/-- All normal subgroups below R are bounded using the same number of summands. -/
theorem translates [Finite F] [Finite V] [R.Normal] (hi : Irreducible H.subtype)
    (hu : Minimal (· ∈ irreps R) U) :
    ∃ t : ℕ, 0 < t ∧ Nat.card V = Nat.card U ^ t ∧
      ∀ (A : Subgroup H) [A.Normal] (ha : A ≤ R),
        Nat.card A ≤ order (stable_of_le hu.prop.1 ha) ^ t := by
  let S := {W : Submodule F V | ∃ (hw : Stable R W) (t : ℕ), 0 < t ∧
    Nat.card W = Nat.card U ^ t ∧ ∀ (A : Subgroup H) [A.Normal] (ha : A ≤ R),
      order (stable_of_le hw ha) ≤ order (stable_of_le hu.prop.1 ha) ^ t}
  have hU : U ∈ S := ⟨hu.prop.1,1,by decide,(pow_one _).symm,fun _ _ _ => (pow_one _).ge⟩
  obtain ⟨W,hmax⟩ := (Set.toFinite S).exists_maximal ⟨U,hU⟩
  obtain ⟨hw,t,ht,he,hb⟩ := hmax.prop
  by_cases htop : W = ⊤
  · subst W
    rw [Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule F V) ≃ₗ[F] V).toEquiv] at he
    refine ⟨t,ht,he,fun A _ ha => ?_⟩
    rw [← order_top (stable_of_le hw ha)]
    exact hb A ha
  obtain ⟨g,hg,hd⟩ := escape hi hu hw htop
  apply (hg (le_sup_right.trans (hmax.2 _ le_sup_left))).elim
  refine ⟨stable_sup hw (stable_image hu.prop.1 g),t+1,Nat.succ_pos _,?_,fun A _ ha => ?_⟩
  · rw [card_sup hd,he,← Nat.card_congr (g.val.submoduleMap U).toEquiv,pow_succ]
  rw [pow_succ]
  exact (order_sup (stable_of_le hw ha) (stable_image (stable_of_le hu.prop.1 ha) g)).trans
    (Nat.mul_le_mul (hb A ha) (order_translate _ g).le)

end GI.Abelian.Heavy.Dual
