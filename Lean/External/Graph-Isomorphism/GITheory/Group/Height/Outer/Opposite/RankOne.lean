module

public import GITheory.Group.Height.Outer.Opposite.Orbit
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Conjugates

@[expose] public section

/-!
# A rank-one chart of conjugate Sylow subgroups

If the first root parametrizes all other conjugates, fixing that root
pointwise and the chosen opposite setwise fixes the whole chart. For
simple groups this makes restriction to one root faithful on the pair.
-/

namespace GI.Height.OuterBudget.Opposite

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] {U : Subgroup G} {w : G} {p : ℕ}

theorem rank_one [Finite G] [Fact p.Prime] (hU : ∃ S : Sylow p G, S.toSubgroup = U)
    (hw : turn U w ≠ U) (ho : ∀ g, turn U g = U ∨ ∃ u ∈ U, turn U g = turn U (u*w))
    (a : MulAut G) : ∃ t : G, MulAut.conj t * a ∈ pair U (turn U w) := by
  apply normalize hU _ a
  intro b hb
  have e := turn_map U b w
  rw [hb] at e
  rcases ho (b w) with h | ⟨u,hu,h⟩
  · exact (hw ((MulAction.injective b) (show b • turn U w = b • U from
      e.trans (h.trans hb.symm)))).elim
  · rw [turn_mul] at h
    exact ⟨u,U.le_normalizer hu,e.trans h⟩

theorem rank_one_ext [IsSimpleGroup G] (hw : turn U w ≠ U)
    (ho : ∀ g, turn U g = U ∨ ∃ u ∈ U, turn U g = turn U (u*w))
    (a : pair U (turn U w)) (ha : ∀ x ∈ U, a.val x = x) : a = 1 := by
  have hn : normalizer (U : Set G) ≠ ⊤ := fun he =>
    hw (mem_normalizer_iff_map_conj_eq.mp (he.symm ▸ mem_top w))
  obtain ⟨hu,hv⟩ := (mem_pair U _ _).mp a.property
  apply Subtype.ext
  apply Quad.fixed_conjugates U hn a.val hu
  intro g
  change (turn U g).map a.val.toMonoidHom = turn U g
  rcases ho g with h | ⟨u,hu',h⟩
  · rw [h,hu]
  rw [h,turn_mul,turn_map,hv,ha u hu']

end GI.Height.OuterBudget.Opposite
