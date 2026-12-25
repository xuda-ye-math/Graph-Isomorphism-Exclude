module

public import GITheory.Abelian.Heavy.Normalizer.Costs
public import GITheory.Abelian.Heavy.Normalizer.Lift
public import GITheory.Group.Linear.Primitive

@[expose] public section

/-!
# Primitive linear outer actions

The quotient by a normal subgroup and its centralizer has polynomial
order on a primitive module. A large simple component cancels, and
otherwise the entire group has polynomial order. No general linear
normalizer estimate is used.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.RadicalFree GI.Linear Subgroup
open scoped GI.Linear

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} {c : ℕ}

theorem class_two_order {A E : Subgroup H} [A.Normal] [E.Normal] (h : Core A E)
    (hp : Linear.Primitive H) :
    Nat.card H ≤ Nat.card V^11 * Nat.card (Core.residual A E) := by
  let q := Simple.conjugation (MulEquiv.refl E)
  have he : q.ker = centralizer (E : Set H) := Simple.conjugation_kernel _
  have ht := q.range.card_le_card_group.trans (h.automorphism_cost hp)
  have ha := h.abelian
  have hk : Nat.card q.ker ≤ Nat.card (Core.residual A E) * Nat.card V := by
    rw [he,card_eq_card_quotient_mul_card_subgroup (A.subgroupOf (centralizer (E : Set H))),
      Nat.card_congr (subgroupOfEquivOfLe h.central).toEquiv]
    exact Nat.mul_le_mul_left _ (Scalar.card A hp).le
  rw [← q.ker.card_mul_index,index_ker]
  apply (Nat.mul_le_mul hk ht).trans
  rw [mul_assoc,← pow_succ',mul_comm]

theorem primitive_alternative {Q : Type} [Group Q] [Finite Q] (bound : Simple.OuterOrder.{0} c)
    (hp : Linear.Primitive H) (C : Subgroup H) [C.Normal] (p : C →* Q)
    (ho : Function.Surjective p) (hz : p.ker ≤ center C) (hr : RadicalFree Q)
    (hmove : ∀ g : H, ∃ e : MulAut Q, ∀ x : C, p (MulAut.conjNormal g x) = e (p x)) :
    Nat.card Q ≤ Nat.card V^(5+2*c) ∨
      ∀ N : Subgroup H, ∀ [N.Normal], Nat.card (H ⧸ envelope N) ≤ Nat.card V^(c+1) := by
  let _ := Fintype.ofFinite (minima Q)
  obtain ⟨P⟩ := hr.powers
  let D := fun i => Classical.choice (exists_lift p ho (component P i) (component_injective P i))
  let u := fun i => C.subtype.comp (D i).L.subtype
  let σ := fun i => H.subtype.comp (u i)
  let b := fun i => Nat.card (simpleType P i)
  have hu : ∀ i, Function.Injective (u i) := fun i =>
    C.subtype_injective.comp (D i).L.subtype_injective
  have ha : Family.Active Finset.univ σ := by
    intro i _ he
    have := (D i).onto.nontrivial
    obtain ⟨x,hx⟩ := exists_ne (1 : (D i).L)
    exact hx (hu i (H.subtype_injective ((DFunLike.congr_fun he x).trans (map_one (σ i)).symm)))
  have hc : Family.Commuting Finset.univ σ := by
    intro i _ j _ hne a d
    have hle := (D i).commute (D j) hz (components_commute P i j hne)
    have he := mem_centralizer_iff.mp (hle a.property) d.val d.property
    have he' := congrArg (H.subtype.comp C.subtype) he.symm
    rw [map_mul,map_mul] at he'
    exact DFunLike.congr_fun he'
  have hm : Family.Permuted Finset.univ σ b H := by
    intro g i _
    obtain ⟨e,he⟩ := hmove g
    let v : MulAut C := MulAut.conjNormal g
    obtain ⟨j,hj,hle⟩ := lift_transport P D hz e v he i
    refine ⟨j,Finset.mem_univ j,hj,?_⟩
    exact fun x => ⟨⟨v x.val,hle (mem_map_of_mem v.toMonoidHom x.property)⟩,rfl⟩
  by_cases hs : ∀ i, b i ≤ Nat.card V
  · exact Or.inl (small_residual bound hr P D hp hm ha hc hs)
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  have hn := hm.large hp ha hc (fun j => (D j).order) (Finset.mem_univ i) hi
  exact Or.inr (fun N _ => large_lift (D i) hz bound hp (u i) (hu i) hn hi N)

theorem primitive (bound : Simple.OuterOrder.{0} c) (hp : Linear.Primitive H)
    (N : Subgroup H) [N.Normal] :
    Nat.card (H ⧸ envelope N) ≤ Nat.card V^(16+2*c) := by
  obtain ⟨A,E,hA,_,_,h⟩ := Core.exists_for H
  let C := centralizer (E : Set H)
  let Z := A.subgroupOf C
  let p := QuotientGroup.mk' Z
  have hz : p.ker ≤ center C := by
    rw [QuotientGroup.ker_mk']
    intro a ha
    exact mem_center_iff.mpr fun x => Subtype.ext (mem_centralizer_iff.mp x.property _ (h.le ha)).symm
  have hmove : ∀ g : H, ∃ e : MulAut (C ⧸ Z), ∀ x : C, p (MulAut.conjNormal g x) = e (p x) := by
    intro g
    let u : MulAut C := MulAut.conjNormal g
    have he : Z.map u.toMonoidHom = Z := by
      ext x
      rw [mem_map_equiv]
      constructor
      · intro hx
        have hn : u (u.symm x) ∈ Z := hA.conj_mem _ hx g
        rwa [MulEquiv.apply_symm_apply] at hn
      intro hx
      exact hA.conj_mem _ hx g⁻¹
    exact ⟨QuotientGroup.congr Z Z u he,fun _ => rfl⟩
  rcases primitive_alternative bound hp C p (QuotientGroup.mk'_surjective Z) hz
      h.radicalFree hmove with hs|hl
  · apply (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)).trans
    apply (class_two_order h hp).trans
    rw [show 16+2*c = 11+(5+2*c) by omega,pow_add]
    exact Nat.mul_le_mul_left _ hs
  exact (hl N).trans (Nat.pow_le_pow_right Nat.card_pos (by omega))

end GI.Abelian.Heavy.Normalizer
