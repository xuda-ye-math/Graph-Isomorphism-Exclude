module

public import GIReduce.Vector.Homogeneous.Quartic.System.Copy
public import GITheory.Abelian.Types.Center
public import GITheory.Algebra.Finite.Solvable.Common

@[expose] public section

/-!
# Reducedness of a normal restriction's commutant center

In a homogeneous module the kernel action and its commuting algebra
have no common nonzero proper invariant subspace. Apply this to the
common kernel of all square-zero central endomorphisms.
-/

namespace GI.Vector.Homogeneous.Split.Model

open GI.FiniteAlgebra GI.FiniteAlgebra.Solvable GI.Abelian Module
open scoped IsMulCommutative

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K B : Subgroup G} (D : Model ρ K)

theorem copy_entry (i j : Fin D.l) :
    (D.insertCopy i).comp (D.pull j) ∈ ρ.intertwiners K := by
  apply (ρ.intertwines_iff _ _).mpr
  intro g hg
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp,LinearMap.comp_apply,D.pull_act j ⟨g,hg⟩,D.insertCopy_act]

include D in
theorem full_of_invariant (C : Submodule F V)
    (hs : ∀ (k : K) (x : V), x ∈ C → ρ.act k.val x ∈ C)
    (hc : ∀ T ∈ ρ.intertwiners K, ∀ x ∈ C, T x ∈ C)
    (hn : C ≠ ⊥) : C = ⊤ := by
  let W := C.comap D.diagonal
  have hw : W ≠ ⊥ := by
    intro he
    apply hn
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply D.pull_ext
    intro i
    rw [map_zero]
    exact (Submodule.eq_bot_iff _).mp he _ (hc _ (D.copy_intertwines i) x hx)
  have htop : W = ⊤ := by
    refine (D.action_simple W ?_).resolve_left hw
    rintro k _ ⟨x,hx,rfl⟩
    change D.diagonal (D.action.act k x) ∈ C
    rw [D.diagonal_act]
    exact hs k _ hx
  have hall (x : D.U) : D.diagonal x ∈ C :=
    show x ∈ W from htop.symm ▸ Submodule.mem_top
  apply top_unique
  intro x _
  rw [← D.sum_insertCopy x]
  apply Submodule.sum_mem
  intro i _
  have he := hc _ (D.copy_entry i i) _ (hall (D.pull i x))
  rwa [LinearMap.comp_apply,D.pull_diagonal] at he

include D in
theorem center_reduced [Finite V] [B.Normal] (h : B ≤ K) :
    IsReduced (Types.center ρ B) := by
  have : Nontrivial D.U := D.simple.nontrivial
  have : Nontrivial V := D.diagonal_injective.nontrivial
  by_contra hr
  apply common_proper (Types.center ρ B) 2 hr
  apply D.full_of_invariant _ _ _ (common_nonzero _ _)
  · intro k x hx
    exact (common_stable _ _ ρ (Types.center_normalized ρ B) k.val).le ⟨x,hx,rfl⟩
  intro T ht x hx b hb
  have ht' : T ∈ ρ.intertwiners B :=
    (ρ.intertwines_iff _ _).mpr fun g hg => (ρ.intertwines_iff _ _).mp ht g (h hg)
  have he := ((Types.mem_center _ _ _).mp b.property).2 T ht'
  rw [← mul_apply_eq_comp,← he,mul_apply_eq_comp,hx b hb,map_zero]

end GI.Vector.Homogeneous.Split.Model
