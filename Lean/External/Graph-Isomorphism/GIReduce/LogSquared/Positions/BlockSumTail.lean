module

public import GIReduce.LogSquared.Positions.BlockInside

@[expose] public section

/-!
# Aligning the common sum with the preceding right coset
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module
variable {A Z : Type} [Ring A] [AddCommGroup Z] [Module A Z]
    {C B X Y : Submodule A Z}

variable {k G : Type} [Field k] [Group G] [Module k Z]

namespace Cover
variable (U : Cover A k G Z)

variable (hb : U.Stable B) (c : GeneratorCoset G)
    (hc : c.solutions = {g | U.move (X ⊔ B) g = Y ⊔ B})

include hc in
theorem carries_sum : U.move (X ⊔ B) c.rep = Y ⊔ B := by
  show c.rep ∈ {g | U.move (X ⊔ B) g = Y ⊔ B}
  rw [← hc]
  exact mem_rightSet_self _ _

include hc in
theorem sum_stable : (U.restrict (Tail.group c)).Stable (X ⊔ B) := by
  intro g
  apply U.move_inj c.rep
  change U.move (U.move (X ⊔ B) g.val) c.rep = U.move (X ⊔ B) c.rep
  rw [← U.move_mul, U.carries_sum c hc]
  show g.val*c.rep ∈ {g | U.move (X ⊔ B) g = Y ⊔ B}
  rw [← hc, GeneratorCoset.solutions, mem_rightSet, mul_inv_cancel_right]
  exact g.property

include hb hc in
theorem sum_aligned : U.move Y c.rep⁻¹ ⊔ B = X ⊔ B := by
  have he : U.move (Y ⊔ B) c.rep⁻¹ = X ⊔ B :=
    (U.spaces.act_eq_iff _ _ c.rep).mp (U.carries_sum c hc)
  rwa [U.move_sup,hb] at he

include hb hc in
theorem sum_needed (g : G) (h : U.move X g = Y) : g ∈ c.solutions := by
  rw [hc,Set.mem_ofPred_eq,U.move_sup,h,hb]

variable [Algebra k A] [IsScalarTower k A Z]

abbrev spaceAction (hc : c.solutions = {g | U.move (X ⊔ B) g = Y ⊔ B}) :=
  (U.restrict (Tail.group c)).inside (U.sum_stable c hc)

include hb in
theorem sum_smaller :
    {g | (U.spaceAction c hc).move (X.submoduleOf (X ⊔ B)) g =
      (U.move Y c.rep⁻¹).submoduleOf (X ⊔ B)} = Tail.smaller c U.spaces X Y := by
  ext g
  exact (U.restrict _).inside_iff (U.sum_stable c hc) le_sup_left
    (le_sup_left.trans (U.sum_aligned hb c hc).le) g

end Cover

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

