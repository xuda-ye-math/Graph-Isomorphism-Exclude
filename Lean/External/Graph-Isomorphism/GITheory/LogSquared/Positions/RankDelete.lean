module

public import GITheory.LogSquared.Positions.RankHalf

@[expose] public section

/-!
# A central joint kernel makes each coordinate removable
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankDelete
variable {G : Type} [Group G]

theorem derived_commutes (K L : Subgroup G) [K.Normal] [L.Normal]
    (he : K ⊓ L ≤ center G) : ⁅L,L⁆ ≤ centralizer (K : Set G) := by
  have h : ⁅K,L⁆ ≤ center G := (commutator_le_inf K L).trans he
  have e : ⁅⁅K,L⁆,L⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr (h.trans (center_le_centralizer _))
  have e' : ⁅⁅L,K⁆,L⁆ = ⊥ := by rw [commutator_comm L K,e]
  exact commutator_eq_bot_iff_le_centralizer.mp (commutator_commutator_eq_bot_of_rotate e' e)

variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

omit [Fintype I] [∀ i, Finite (T i)] in
theorem noncommuting (p : G →* ∀ i, T i) (hp : Surjective p)
    (hk : p.ker ≤ center G) (j : I) :
    ¬ IsMulCommutative (centralizer ((coord p j).ker : Set G)) := by
  classical
  let K := (coord p j).ker
  let L := (project p (fun i => i ≠ j)).ker
  have he : K ⊓ L ≤ center G := by
    apply le_trans _ hk
    apply le_ker
    intro i a ha
    by_cases h : i = j
    · subst i; exact ha.1
    exact congrFun (MonoidHom.mem_ker.mp ha.2) (⟨i,h⟩ : {i // i ≠ j})
  have hf : L.map (coord p j) = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨x,hx⟩ := hp (Function.update (1 : ∀ i, T i) j t)
    refine ⟨x,MonoidHom.mem_ker.mpr (funext fun i => ?_),?_⟩
    · change p x i.val = 1
      rw [hx,Function.update_of_ne i.property]; rfl
    change p x j = t
    rw [hx,Function.update_self]
  intro ha
  have hd : ⁅L,L⁆.map (coord p j) = ⊤ := by
    rw [map_commutator,hf,← commutator_def,Group.IsPerfect.commutator_eq_top]
  have h : (centralizer (K : Set G)).map (coord p j) = ⊤ :=
    top_unique (hd.symm.le.trans (map_mono (derived_commutes K L he)))
  have hs : Surjective ((coord p j).comp (centralizer (K : Set G)).subtype) := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.subtype_range,h]
  exact Group.IsPerfect.not_isSolvable (T j) (Group.isSolvable_of_surjective hs)

omit [∀ i, Finite (T i)] in
theorem others (p : G →* ∀ i, T i) (hp : Surjective p) (j : I) :
    Surjective ((project p (fun i => i ≠ j)).comp (coord p j).ker.subtype) := by
  classical
  apply normal_surjective (project_surjective hp _) _
  intro i
  apply top_unique
  intro t _
  obtain ⟨x,hx⟩ := hp (Function.update (1 : ∀ i, T i) i.val t)
  refine ⟨x,?_,?_⟩
  · change p x j = 1
    rw [hx,Function.update_of_ne (Ne.symm i.property)]; rfl
  change p x i.val = t
  rw [hx,Function.update_self]

end RankDelete

end GI.LogSquared.Positions
end

