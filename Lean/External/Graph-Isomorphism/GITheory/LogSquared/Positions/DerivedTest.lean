module

public import GITheory.LogSquared.Positions.ConstituentDrop

@[expose] public section

/-!
# Taking the derived group preserves a failed tuple test
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open Subgroup

variable [IsSimpleGroup T] [Group.IsPerfect T] (p : J →* T)

omit [IsSimpleGroup T] in
theorem full_bracket {A : Subgroup J} (ha : A.map p = ⊤) : ⁅A,A⁆.map p = ⊤ := by
  rw [map_commutator,ha,← commutator_def,Group.IsPerfect.commutator_eq_top]

omit [IsSimpleGroup T] in
theorem derived_onto (hp : Function.Surjective p) :
    (commutator J).map p = ⊤ :=
  full_bracket p (map_top_of_surjective p hp)

theorem centralizer_killed {N : Subgroup J}
    (hn : N.map p = ⊤) : centralizer (N : Set J) ≤ p.ker := by
  intro x hx
  have e : p x ∈ center T := by
    apply mem_center_iff.mpr
    intro t
    obtain ⟨g,hg,rfl⟩ := mem_map.mp (show t ∈ N.map p from hn.symm ▸ mem_top _)
    rw [← map_mul,← map_mul,mem_centralizer_iff.mp hx g hg]
  rwa [Simple.center_bot,mem_bot] at e

omit [IsSimpleGroup T] in
theorem lift_derived (q : (J.subtype.comp (commutator J).subtype).range →* T)
    (he : ∀ x : commutator J, q ((J.subtype.comp (commutator J).subtype).rangeRestrict x) = p x.val)
    (h : Sees q n) : Sees p n := by
  classical
  obtain ⟨l,hl,t,ht⟩ := h
  let A := (natural J).atPoints l.toFinset
  by_cases ha : A.map p = ⊤
  · obtain ⟨g,hg,e⟩ := mem_map.mp (show t ∈ ⁅A,A⁆.map p from (full_bracket p ha).symm ▸ mem_top _)
    have hm : g ∈ commutator J := commutator_mono le_top le_top hg
    have hg' : g ∈ A := commutator_le_self A hg
    exfalso
    apply ht _ _ ((he ⟨g,hm⟩).trans e)
    intro x hx
    exact (g.val.symm_apply_eq.mp (((natural J).mem_atPoints _ _).mp hg'
      x (List.mem_toFinset.mpr hx))).symm
  obtain ⟨u,hu⟩ := SetLike.exists_notMem_of_ne_top _ ha
  refine ⟨l,hl,u,fun g hg e => hu ⟨g,?_,e⟩⟩
  exact ((natural J).mem_atPoints _ _).mpr fun x hx =>
    natural_fix g x (hg x (List.mem_toFinset.mp hx))

end Test

end GI.LogSquared.Positions
end

