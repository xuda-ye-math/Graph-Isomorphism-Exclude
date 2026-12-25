module

public import GIReduce.LogSquared.Positions.TreeCutPrime

@[expose] public section

/-!
# The residual stabilizer of a line acts through a commutative image
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (ρ : LinearRight F G V) (v w : V)
open GI.LogSquared.Classical.Natural

theorem axis_span (F : Type) [Field F] [Module F V] (x : V) :
    rowSpan F [x] = Submodule.span F {x} := by
  simp [rowSpan]

theorem axis_rank (F : Type) [Field F] [Module F V] (x : V) :
    finrank F (rowSpan F [x]) ≤ 1 := by
  rw [axis_span]
  by_cases h : x = 0
  · subst x
    rw [Submodule.span_zero_singleton,finrank_bot]
    exact Nat.zero_le _
  exact (finrank_span_singleton h).le

theorem move_axis (g : G) :
    ρ.subspaces.act (rowSpan F [v]) g = rowSpan F [ρ.act g v] := by
  rw [LinearRight.subspaces_act,axis_span,Submodule.map_span,Set.image_singleton,axis_span]

def axes := {g | ρ.subspaces.act (rowSpan F [v]) g = rowSpan F [w]}

theorem needed_axis : {g | ρ.act g v = w} ⊆ axes ρ v w := by
  intro g hg
  change ρ.subspaces.act (rowSpan F [v]) g = rowSpan F [w]
  rw [move_axis,show ρ.act g v = w from hg]

variable (c : GeneratorCoset G) (hc : c.solutions = axes ρ v w)

include hc in
theorem axis_rep : ρ.subspaces.act (rowSpan F [v]) c.rep = rowSpan F [w] := by
  change c.rep ∈ axes ρ v w
  rw [← hc]
  exact mem_rightSet_self _ _

include hc in
theorem axis_group : (ρ.comap (Tail.group c).subtype).Stable (rowSpan F [v]) := by
  intro g
  apply (ρ.subspaces.actEquiv c.rep).injective
  change ρ.subspaces.act (ρ.subspaces.act (rowSpan F [v]) g.val) c.rep =
    ρ.subspaces.act (rowSpan F [v]) c.rep
  rw [← RightAction.act_mul,axis_rep ρ v w c hc]
  change g.val*c.rep ∈ axes ρ v w
  rw [← hc,GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
  exact g.property

include hc in
theorem axis_target : ρ.act c.rep⁻¹ w ∈ rowSpan F [v] := by
  have he := (ρ.subspaces.act_eq_iff _ _ c.rep).mp (axis_rep ρ v w c hc)
  rw [← he,move_axis]
  exact row_mem (by simp)

end Cut

end Mixed
end GI.LogSquared.Positions
end

