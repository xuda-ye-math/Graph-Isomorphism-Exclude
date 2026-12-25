module

public import GITheory.Group.Services.Search.Regular

@[expose] public section

/-!
# Primitive groups with no regular normal subgroup

Every nontrivial normal subgroup contains the same minimal normal
subgroup. Its intersection with each point stabilizer is nontrivial.
The stabilizer surjects onto the quotient, so the commutator subgroup
of the hull of an abelian normal subgroup of the stabilizer recovers
the minimal normal subgroup.
-/

namespace GI.Service.Dense

open Subgroup

variable {G X : Type*} [Group G] [Finite G] [Finite X] {ρ : RightAction G X}
    (hp : ρ.Primitive) (hf : Function.Injective ρ.toPerm) (hd : Dense ρ)
    {N : Subgroup G} [N.Normal] (hn : MinimalNormal N)

include hd

omit [Finite G] in
theorem stabilizer_ne (x : X) (he : N ≠ ⊥) : N.subgroupOf (ρ.stabilizer x) ≠ ⊥ := by
  intro hb
  have hfree : ρ.FreeAt N x := by
    intro g hg heq
    have hm : (⟨g,heq⟩ : ρ.stabilizer x) ∈ N.subgroupOf (ρ.stabilizer x) := hg
    rw [hb,mem_bot] at hm
    exact congrArg Subtype.val hm
  exact (hd N inferInstance he).not_ge (Nat.card_le_card_of_injective
    (fun a : N => ρ.act x a.val) (fun a b h => Subtype.ext (hfree.unique a.property b.property h)))

omit [Finite G] in
theorem point_ne [Nontrivial G] (x : X) : ρ.stabilizer x ≠ ⊥ := by
  intro he
  apply hd.stabilizer_ne x (top_ne_bot (α := Subgroup G))
  rw [he]
  exact Subgroup.eq_bot_iff_forall _ |>.mpr fun _ _ => Subsingleton.elim _ _

include hp hf

omit hd [Finite G] [Finite X] in
theorem onto (x : X) (he : N ≠ ⊥) :
    Function.Surjective ((QuotientGroup.mk' N).comp (ρ.stabilizer x).subtype) := by
  intro y
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N y
  obtain ⟨n,hn⟩ := hp.normal_transitive hf N he (ρ.act x g) x
  have hs : g * n.val ∈ ρ.stabilizer x := by
    rw [RightAction.mem_stabilizer,RightAction.act_mul]
    exact hn
  refine ⟨⟨_,hs⟩,?_⟩
  change QuotientGroup.mk' N (g*n.val) = _
  rw [map_mul,show QuotientGroup.mk' N n.val = 1 from
    (QuotientGroup.eq_one_iff _).mpr n.property,mul_one]

omit [Finite G] [Finite X] in
theorem nonabelian (he : N ≠ ⊥) : ¬ IsMulCommutative N := by
  intro ha
  exact (hd N inferInstance he).ne (hp.abelian_card hf he).symm

include hn

omit [Finite G] in
theorem least {J : Subgroup G} [J.Normal] (hj : J ≠ ⊥) : N ≤ J := by
  apply (hn.inf_eq_bot_or_le (N := J)).resolve_left
  intro he
  have hle : N ≤ centralizer (J : Set G) :=
    commutator_eq_bot_iff_le_centralizer.mp (bot_unique ((commutator_le_inf _ _).trans he.le))
  obtain ⟨x⟩ := hp.nontrivial.to_nonempty
  have hfree := RightAction.free_centralizer hf (hp.normal_transitive hf J hj) x
  exact (hd N inferInstance hn.nontrivial).not_ge (Nat.card_le_card_of_injective
    (fun a : N => ρ.act x a.val) (fun a b h => Subtype.ext
      (hfree.unique (hle a.property) (hle b.property) h)))

omit [Finite G] in
theorem closure_eq {g : G} (hg : g ∈ N) (hne : g ≠ 1) : normalClosure {g} = N := by
  refine le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr hg))
    (hd.least hp hf hn ?_)
  intro he
  exact hne (mem_bot.mp (he ▸
    (show g ∈ normalClosure {g} from subset_normalClosure (Set.mem_singleton _))))

variable {x : X} {D : Subgroup (ρ.stabilizer x)} [D.Normal]

omit [Finite G] [D.Normal] in
theorem hull_eq (he : D ≠ ⊥) (hl : D ≤ N.subgroupOf (ρ.stabilizer x)) : hull D = N :=
  le_antisymm (hull_le _ hl) (hd.least hp hf hn (hull_nontrivial he))

omit [Finite G] in
theorem derived_eq (he : D ≠ ⊥) (ha : IsMulCommutative D) : ⁅hull D,hull D⁆ = N := by
  refine le_antisymm (derived_le (onto hp hf x hn.nontrivial) D ha) (hd.least hp hf hn ?_)
  rw [Ne,commutator_eq_bot_iff_le_centralizer,le_centralizer_iff_isMulCommutative]
  exact hd.nonabelian hp hf (hull_nontrivial he)

end GI.Service.Dense
