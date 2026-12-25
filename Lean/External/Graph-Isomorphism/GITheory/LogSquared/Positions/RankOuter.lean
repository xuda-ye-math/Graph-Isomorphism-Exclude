module

public import GITheory.LogSquared.Positions.RankPermutation
public import GITheory.LogSquared.Positions.FamilyCutoff

@[expose] public section

/-!
# Simultaneous sections of outer groups have bounded order
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
open GI.Simple
variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

variable {G S : Type} [Group G] [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S]

def outerCap : ℕ := Test.familyBound ^ CFSG.Scale.outerPower

omit [∀ i, Finite (T i)] in
theorem outer_card (main : CFSG) (h : IsSection (Outer S) (∀ i, T i)) :
    Nat.card (∀ i, T i) ≤ max 1 outerCap := by
  obtain ⟨K,f,hf⟩ := h
  by_cases hs : Nat.card S ≤ Test.familyBound
  · apply le_trans _ (le_max_right _ _)
    have ho := main.factors.outer_order S _ (embeds_minIndex S)
    exact (Nat.card_le_card_of_surjective f hf).trans
      (K.card_le_card_group.trans (ho.trans (Nat.pow_le_pow_left (minIndex_le_card.trans hs) _)))
  have := Test.large_of_cfsg main S (Nat.lt_of_not_ge hs)
  have : IsEmpty I := ⟨fun i => Group.IsPerfect.not_isSolvable (T i)
    (Group.isSolvable_of_surjective (coord_surjective hf i))⟩
  rw [Nat.card_pi,Fintype.prod_empty]
  exact le_max_left _ _

omit [∀ i, Group.IsPerfect (T i)] in
theorem card_floor : 2 ^ Fintype.card I ≤ Nat.card (∀ i, T i) := by
  rw [Nat.card_pi,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod fun _ _ => Finite.one_lt_card

variable {A : Type} [Finite A] [Nonempty A] {M : Subgroup G} [M.Normal]
    (e : M ≃* (A → S)) (hm : MinimalNormal M)
    (p : G →* ∀ i, T i) (hp : Surjective p) (hM : M ≤ p.ker)
    (hZ : centralizer (M : Set G) ≤ p.ker)
include hm hp hM hZ

omit [∀ i, Finite (T i)] [Finite S] in
theorem outer_section :
    IsSection (Outer S) (∀ i : {i // ¬ (indexPerm e).ker ≤ (coord p i).ker}, T i.val) := by
  classical
  let K := (indexPerm e).ker
  let Q := fun i => ¬ K ≤ (coord p i).ker
  let a := Classical.arbitrary A
  have hQ (i : Subtype Q) : K.map (coord p i.val) = ⊤ :=
    map_ker_eq_top _ (coord_surjective hp i.val) _ i.property
  have hN := normal_surjective (project_surjective hp Q) K hQ
  have hk : (onOuter e a).ker ≤ ((project p Q).comp K.subtype).ker := by
    apply le_ker
    intro i
    exact through_outer e hm a (coord p i.val) (coord_surjective hp i.val)
      (fun _ hu => congrFun (MonoidHom.mem_ker.mp (hM hu)) _)
      (fun _ hu => congrFun (MonoidHom.mem_ker.mp (hZ hu)) _) i.property
  obtain ⟨q,hq,_⟩ := descend_range _ _ hN hk
  exact ⟨_,q,hq⟩

end RankLayer

end GI.LogSquared.Positions
end

