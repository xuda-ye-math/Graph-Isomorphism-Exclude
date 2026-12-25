module

public import GITheory.Group.Semisimple.Orders
public import Mathlib.GroupTheory.GroupAction.Primitive

@[expose] public section

/-!
# Primitive models of simple groups

Replacing any faithful action by the coset action of a maximal subgroup
over a moved point's stabilizer preserves faithfulness for a simple group.
The new degree does not exceed the original one.
-/

namespace GI

open Equiv MulAction

universe u

variable {T : Type u} [Group T] [Finite T] [Nontrivial T] {d : ℕ}

theorem EmbedsSym.maximal (h : EmbedsSym d T) :
    ∃ K : Subgroup T, IsCoatom K ∧ K.index ≤ d := by
  classical
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := exists_ne (1 : T)
  have hm : ∃ x, f g x ≠ x := by
    by_contra! hx
    exact hg (hf ((Perm.ext hx).trans f.map_one.symm))
  obtain ⟨x,hx⟩ := hm
  let : MulAction T (Fin d) := MulAction.compHom _ f
  let H := stabilizer T x
  have hp : H ≠ ⊤ := fun h => hx (show g ∈ H from h.symm ▸ Subgroup.mem_top g)
  have hd : H.index ≤ d := by
    rw [show H = stabilizer T x from rfl,index_stabilizer]
    simpa using Set.ncard_le_card (orbit T x)
  obtain ⟨K,hK,hHK⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hp
  exact ⟨K,hK,(Nat.le_of_dvd (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le hHK)).trans hd⟩

omit [Nontrivial T] in
theorem EmbedsSym.primitive [IsSimpleGroup T] (h : EmbedsSym d T) :
    ∃ (X : Type u) (_ : Finite X) (G : Subgroup (Perm X)),
      Nat.card X ≤ d ∧ IsPreprimitive G X ∧ Nonempty (T ≃* G) := by
  obtain ⟨K,hK,hd⟩ := h.maximal
  rw [K.index_eq_card] at hd
  have hnt := Subgroup.one_lt_index_of_ne_top hK.ne_top
  rw [K.index_eq_card] at hnt
  have : Nontrivial (T ⧸ K) := Finite.one_lt_card_iff_nontrivial.mp hnt
  have : IsPreprimitive T (T ⧸ K) :=
    (isCoatom_stabilizer_iff_preprimitive T (QuotientGroup.mk (1 : T) : T ⧸ K)).mp
      ((stabilizer_quotient K).symm ▸ hK)
  let f := toPermHom T (T ⧸ K)
  have hcore : K.normalCore = ⊥ :=
    K.normalCore_normal.eq_bot_or_eq_top.resolve_right fun he =>
      hK.ne_top (top_unique (he ▸ K.normalCore_le))
  have hi : Function.Injective f := f.ker_eq_bot_iff.mp (K.normalCore_eq_ker.symm.trans hcore)
  let e : (T ⧸ K) →ₑ[f.rangeRestrict] (T ⧸ K) := ⟨id,fun _ _ => rfl⟩
  exact ⟨T ⧸ K,inferInstance,f.range,hd,
    IsPreprimitive.of_surjective (f := e) Function.surjective_id,⟨MonoidHom.ofInjective hi⟩⟩

end GI


