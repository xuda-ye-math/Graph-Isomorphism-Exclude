module

public import GITheory.LogSquared.Positions.RankBlocks
public import GITheory.LogSquared.Positions.RankMerge

@[expose] public section

/-!
# Rank and field estimates through the same summand
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankBlocks
open Module
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {m : ℕ} (B : Linear.Blocks J m)
    (hi : Linear.Irreducible J.subtype) (i : Fin m)
include hi

theorem imprimitive [FiniteDimensional E V] {c w : ℕ} (main : CFSG)
    (hc : RankThrough.permExponent ≤ c) (hw : 12 ≤ w)
    (ih : ProfileBound (B.restrict i).range (finrank E (B.space i)) c w) :
    ProfileBound J (finrank E V) c w := by
  classical
  intro I _ T _ _ _ _ p hp
  let P := fun j => B.perm.ker ≤ (coord p j).ker
  let Q := fun j => ¬ P j
  have hm := Nat.zero_lt_of_lt i.isLt
  have : Nonempty (Fin m) := ⟨i⟩
  have := B.nontrivial i
  have hP := RankThrough.transitive B.perm main (B.transitive hi)
    _ (project_surjective hp P) (le_ker fun j => j.property)
  rw [Nat.card_fin] at hP
  rw [dimension B hi i]
  refine Profile.combine P hm finrank_pos hw (b := 1) (by simp)
    (hP.trans (Nat.pow_le_pow_right hm hc)) ?_ ?_
  · intro j hj
    have he := RankThrough.degree B.perm (coord p j) (coord_surjective hp j) hj
    rw [Nat.card_fin] at he
    exact he.trans (le_max_of_le_right (Nat.le_self_pow (by decide) m))
  have hQ (j : Subtype Q) : B.perm.ker.map (coord p j.val) = ⊤ :=
    Simple.map_ker_eq_top _ (coord_surjective hp _) B.perm j.property
  have hs : Surjective ((project p Q).comp (B.fixer i).subtype) := by
    intro y
    obtain ⟨x,hx⟩ := normal_surjective (project_surjective hp Q) B.perm.ker hQ y
    exact ⟨Subgroup.inclusion (B.ker_le i) x,hx⟩
  obtain ⟨q,hq,_⟩ := Simple.descend_range (B.restrict i) _ hs
    (le_ker fun j => fixed_kernel B hi i (coord p j.val) (hQ j))
  exact ih q hq

end RankBlocks

end GI.LogSquared.Positions
end

