module

public import GITheory.Group.Services.Search.Hull

@[expose] public section

/-!
# Detecting regular normal subgroups in a primitive action

For any two distinct points the unique element of a regular normal
subgroup transporting the first to the second commutes with the entire
pair stabilizer. Its normal closure is already minimal normal.
-/

namespace GI.Service

open Subgroup

variable {G X : Type*} [Group G] {ρ : RightAction G X} {N : Subgroup G}

def Dense (_ρ : RightAction G X) : Prop :=
  ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → Nat.card X < Nat.card N

abbrev pair (ρ : RightAction G X) (x y : X) := ρ.stabilizer x ⊓ ρ.stabilizer y

theorem stab_bound [Finite X] (ρ : RightAction G X) (x : X) :
    (ρ.stabilizer x).index ≤ Nat.card X := by
  let := MulAction.compHom X ρ.toPerm
  have he : ρ.stabilizer x = MulAction.stabilizer G x := by
    ext g
    exact ρ.act_eq_iff x x g
  rw [he,MulAction.index_stabilizer]
  exact Set.ncard_le_card _

variable [Finite G] [Finite X] (hp : ρ.Primitive) (hf : Function.Injective ρ.toPerm)

include hp hf

theorem pair_bound (x y : X) :
    Nat.card (centralizer (pair ρ x y : Set G)) ≤ Nat.card X ^ 3 := by
  apply (Measure.centralizer_bound hp hf _).trans
  rw [pow_succ',pow_two]
  exact Nat.mul_le_mul_left _ (index_inf_le.trans (Nat.mul_le_mul (stab_bound ρ x) (stab_bound ρ y)))

omit [Finite X] in
theorem minimum_degree [N.Normal] (hn : N ≠ ⊥) : Nat.card X ≤ Nat.card N := by
  obtain ⟨x⟩ := hp.nontrivial.to_nonempty
  exact Nat.card_le_card_of_surjective _ (hp.normal_transitive hf N hn x)

omit [Finite X] in
theorem minimal_of_small [N.Normal] (hn : N ≠ ⊥) (hc : Nat.card N ≤ Nat.card X) :
    MinimalNormal N := by
  refine ⟨hn,fun K _ hk => ?_⟩
  by_cases he : K = ⊥
  · exact Or.inl he
  exact Or.inr (eq_of_le_of_card_ge hk (hc.trans (minimum_degree hp hf he)))

omit [Finite X] in
theorem regular_candidate (hn : ¬ Dense ρ) (x y : X) (hxy : x ≠ y) :
    ∃ g ∈ centralizer (pair ρ x y : Set G), g ≠ 1 ∧ Nat.card (normalClosure {g}) ≤ Nat.card X := by
  unfold Dense at hn
  push Not at hn
  obtain ⟨N,hN,he,hc⟩ := hn
  have ht := hp.normal_transitive hf N he
  obtain ⟨a,ha⟩ := ht x y
  have hax : ρ.act x a.val = y := ha
  have hb := (Nat.bijective_iff_surjective_and_card (fun n : N => ρ.act x n.val)).mpr
    ⟨ht x,le_antisymm hc (minimum_degree hp hf he)⟩
  have hfree : ρ.FreeAt N x := by
    intro z hz heq
    exact congrArg Subtype.val (hb.injective (a₁ := ⟨z,hz⟩) (a₂ := 1)
      (heq.trans (ρ.act_one _).symm))
  refine ⟨a.val,mem_centralizer_iff.mpr ?_,?_,?_⟩
  · intro g hg
    exact (hfree.commutes _ a.property g hg.1 (hax.symm ▸ (show ρ.act y g = y from hg.2))).symm
  · intro h
    rw [h,ρ.act_one] at hax
    exact hxy hax
  · exact (card_le_of_le (normalClosure_le_normal (Set.singleton_subset_iff.mpr a.property))).trans hc

end GI.Service
