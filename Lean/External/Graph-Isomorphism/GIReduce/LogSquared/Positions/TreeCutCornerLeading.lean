module

public import GIReduce.LogSquared.Positions.TreeCutCornerOffset

@[expose] public section

/-!
# The leading offset vanishes even on a binary one-column block
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra MulOpposite
variable {A F : Type} [Ring A] [Field F]
open GI.FiniteAlgebra.Transport Blocks.Sections
variable {G : Type} [Group G] [Algebra F A] (M : Layer A F G)
    (c : RingChart F (allowed M))
variable [Module (frameRing c.b) (bandImage M)]
    (he : ∀ (a : A) (v : bandImage M), (c.π a : frameRing c.b) • v = a • v)
    (h : Untwisted M)

variable (s : ∀ i, Pivot (c.b i)) (i : Fin c.n)

include he in
theorem leading_zero (y : bandImage M) (hy : ∀ u ∈ allowed M, u • y = 0) :
    (allParts c.b s (bandImage M) y i).1 = 0 := by
  let b := c.b i
  let e : frameEnd b := op ((LinearMap.inl b.E b.R b.W).comp (LinearMap.fst b.E b.R b.W))
  have hm : e ∈ frameIdeal (c.b i) := fun _ => rfl
  rw [← c.corner,Ideal.mem_map_iff_of_surjective _ (component_onto c.π c.onto i)] at hm
  obtain ⟨u,hu,heq⟩ := hm
  change c.π u i = e at heq
  apply LinearMap.ext
  intro x
  have h₁ := row_mul c.b s i (bandImage M) (c.π u) y (x,0)
  rw [he,hy u hu,map_zero,heq] at h₁
  exact h₁.symm

include he h in
theorem leading_offset (g : G) (a : Aˣ) (ha : a.val • M.action.act g M.point ∈ bandFibre M)
    (o : Origin M) :
    (allParts c.b s (bandImage M) (projectionOffset M g a o) i).1 = 0 :=
  leading_zero M c he s i _ (offset_killed M h g a ha o)

end Cut

end Mixed
end GI.LogSquared.Positions
end

