module

public import GITheory.LogSquared.Positions.MoveCover
public import GITheory.Group.Abelian.Subdirect

@[expose] public section

/-!
# A supplement with nilpotent kernel and unchanged nonabelian order
-/

noncomputable section
namespace GI.LogSquared.Positions
open Function Subgroup

namespace Supplement
variable {G Q : Type} [Group G] [Group Q] (p : G →* Q)
    [Finite G] [Finite Q]

theorem beta [Group.IsSolvable p.ker] (hp : Surjective p)
    (c : CompositionChain G) (d : CompositionChain Q) : c.beta = d.beta := by
  apply Nat.eq_of_mul_eq_mul_right (abelianOrder.pos G)
  rw [beta_mul_abelianOrder,abelianOrder.surjection p hp,abelianOrder.of_solvable,
    mul_left_comm, beta_mul_abelianOrder,
    Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv,mul_comm]

omit [Finite G] [Finite Q] in
theorem sections [Group.IsSolvable p.ker] {T : Type} [Group T] [IsSimpleGroup T]
    [Group.IsPerfect T] (hs : IsSection G T) : IsSection Q T := by
  apply (hs.simple_extension p).resolve_left
  rintro ⟨L,f,hf⟩
  exact Group.IsPerfect.not_isSolvable T (Group.isSolvable_of_surjective hf)

theorem exists_for (hp : Surjective p) :
    ∃ F : Subgroup G, Surjective (p.comp F.subtype) ∧
      Group.IsNilpotent (p.comp F.subtype).ker ∧
      (∀ (c : CompositionChain F) (d : CompositionChain Q), c.beta = d.beta) ∧
      ∀ (T : Type) [Group T] [IsSimpleGroup T] [Group.IsPerfect T], IsSection F T → IsSection Q T := by
  obtain ⟨D⟩ := RadicalFree.exists_lift p hp (MonoidHom.id Q) injective_id
  have he : p.comp D.L.subtype = D.proj := MonoidHom.ext D.agrees
  have := Movement.kernel_solvable D
  refine ⟨D.L,?_⟩
  rw [he]
  refine ⟨D.onto,?_,beta D.proj D.onto,fun _ _ _ _ => sections D.proj⟩
  have := frattini_nilpotent (G := D.L)
  exact (Group.isNilpotent_congr (subgroupOfEquivOfLe (Movement.in_frattini D))).mp inferInstance

end Supplement

end GI.LogSquared.Positions
end

