module

public import GITheory.LogSquared.Positions.ImageTest
public import GITheory.LogSquared.Positions.Colors
public import GITheory.Group.Linear.Product

@[expose] public section

/-!
# Encoding the two subsets as two vectors in a direct sum
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}
variable {m : ℕ} (B : Linear.Blocks J m)

theorem coordinate (g : J) (i : Fin m) (v : V) :
    (B.project (B.perm g i) (g.val v)).val = g.val (B.project i v).val := by
  obtain ⟨x,rfl⟩ := B.sum.surjective v
  rw [map_sum,map_sum,map_sum]
  have h (j : Fin m) (hj : j ≠ i) :
      B.project (B.perm g i) (g.val (x j).val) = 0 :=
    B.project_other (fun he => hj ((B.perm g).injective he.symm)) ⟨_,B.move g j _⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => h j hj),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => B.project_other (Ne.symm hj) (x j)),B.project_self]
  exact congrArg Subtype.val (B.project_self _ ⟨_,B.move g i (x i)⟩)

theorem support (a : Set (Fin m)) :
    ∃ v : V, ∀ g : J, g.val v = v → g ∈ Colors.setwise (RightAction.ofPerm B.perm) a := by
  classical
  have hn (i : Fin m) := B.nontrivial i
  choose z hz using fun i => exists_ne (0 : B.space i)
  let x : ∀ i, B.space i := fun i => if i ∈ a then z i else 0
  let v := B.coordinates.symm x
  have hs (i : Fin m) : (B.project i v).val ≠ 0 ↔ i ∈ a := by
    have he : B.project i v = x i := congrFun (B.coordinates.apply_symm_apply x) i
    rw [he]
    by_cases h : i ∈ a
    · rw [show x i = z i by simp [x,h]]
      exact iff_of_true (fun he => hz i (Subtype.ext he)) h
    · simp [x,h]
  refine ⟨v,fun g hg i => ?_⟩
  change (B.perm g)⁻¹ i ∈ a ↔ i ∈ a
  have e := coordinate B g ((B.perm g)⁻¹ i) v
  rw [show B.perm g ((B.perm g)⁻¹ i) = i from (B.perm g).apply_symm_apply i,hg] at e
  rw [← hs,← hs i,e,map_ne_zero_iff _ g.val.injective]

end Test

end GI.LogSquared.Positions
end

