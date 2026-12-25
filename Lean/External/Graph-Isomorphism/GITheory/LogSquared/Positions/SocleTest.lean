module

public import GITheory.LogSquared.Positions.PairTest
public import GITheory.Group.Simple.Minimal

@[expose] public section

/-!
# A two-point test when the socle survives
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module


namespace Test
variable {H T X : Type} [Group H] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (σ : RightAction H X) (p : H →* T)

theorem minimal_test (hp : Function.Surjective p) (hk : σ.toPerm.ker ≤ p.ker)
    (M : Subgroup H) [M.Normal] (hm : MinimalNormal M) (hs : ¬ M ≤ p.ker) :
    ∃ x y : X, ∃ t : T, ∀ g, σ.act x g = x → σ.act y g = y → p g ≠ t := by
  apply pair_test σ p hp hk
  intro hc
  apply hs
  apply le_trans _ hc
  apply Subgroup.commutator_eq_bot_iff_le_centralizer.mp
  exact bot_unique ((Subgroup.commutator_le_inf M p.ker).trans
    ((hm.inf_eq_bot_or_le (N := p.ker)).resolve_right hs).le)

theorem almost_simple_test (hp : Function.Surjective p) (hk : σ.toPerm.ker ≤ p.ker)
    (M : Subgroup H) [M.Normal] [IsSimpleGroup M] [Group.IsSolvable (H ⧸ M)] :
    ∃ x y : X, ∃ t : T, ∀ g, σ.act x g = x → σ.act y g = y → p g ≠ t := by
  have hs : ¬ M ≤ p.ker := by
    intro h
    obtain ⟨f,hf⟩ := Simple.descend (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
      p (by rwa [QuotientGroup.ker_mk'])
    have ho : Function.Surjective f := by
      intro t
      obtain ⟨g,rfl⟩ := hp t
      exact ⟨_,hf g⟩
    exact Group.IsPerfect.not_isSolvable T (Group.isSolvable_of_surjective ho)
  apply minimal_test σ p hp hk M _ hs
  refine ⟨fun e => hs (e.le.trans bot_le),?_⟩
  intro K hK hle
  have e := (inferInstance : (K.subgroupOf M).Normal).eq_bot_or_eq_top
  rcases e with e|e
  · left
    apply bot_unique
    exact fun x hx => congrArg Subtype.val
      (show (⟨x,hle hx⟩ : M) ∈ (⊥ : Subgroup M) from e.le (show (⟨x,hle hx⟩ : M) ∈ K.subgroupOf M from hx))
  · right
    exact le_antisymm hle fun x hx => (show (⟨x,hx⟩ : M) ∈ K.subgroupOf M by
      rw [e]; exact Subgroup.mem_top _)

end Test

end GI.LogSquared.Positions
end

