module

public import GITheory.LogSquared.Positions.AxisTest

@[expose] public section

/-!
# A normal subgroup retains its image on any tuple of half the tested length
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup

def across (J : Subgroup (V ≃ₗ[E] V)) (S : Type) : RightAction J (S → V) where
  act x g i := g.val.symm (x i)
  act_one _ := rfl
  act_mul _ _ _ := rfl

theorem retain_tuple [IsSimpleGroup T] [Group.IsPerfect T] {p : J →* T}
    {K : Subgroup J} [K.Normal] (hk : K.map p = ⊤) (hf : ¬ Sees p n)
    {S : Type} [Finite S] (hn : 2 * Nat.card S ≤ n) (x : S → V) (t : T) :
    ∃ g ∈ K, (∀ i, g.val (x i) = x i) ∧ p g = t := by
  classical
  let ρ := across J S
  let _ := Fintype.ofFinite S
  let l := (Finset.univ : Finset S).toList
  have hl : l.length = Nat.card S := by simp [l,Nat.card_eq_fintype_card]
  have h : (K ⊓ ρ.stabilizer x).map p = ⊤ := by
    apply ρ.keep_image p x (A := ⊤) (by rw [normalizer_eq_top]) hk
    intro y
    by_contra he
    obtain ⟨u,hu⟩ := SetLike.exists_notMem_of_ne_top _ he
    apply hf
    refine ⟨l.map x ++ l.map y,by rw [List.length_append,List.length_map,List.length_map,hl]; omega,
      u,fun g hg e => hu ⟨g,⟨⟨mem_top _,?_⟩,?_⟩,e⟩⟩
    · exact funext fun i => natural_fix g _ (hg _ (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨i,by simp [l],rfl⟩))))
    · exact funext fun i => natural_fix g _ (hg _ (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨i,by simp [l],rfl⟩))))
  obtain ⟨g,hg,rfl⟩ := mem_map.mp (show t ∈ (K ⊓ ρ.stabilizer x).map p from h.symm ▸ mem_top _)
  have he : ρ.act x g = x := hg.2
  exact ⟨g,hg.1,fun i => (g.val.symm_apply_eq.mp (congrFun he i)).symm,rfl⟩

end Test

end GI.LogSquared.Positions
end

