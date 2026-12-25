module

public import GIReduce.LogSquared.Positions.TreeCutStripTest

@[expose] public section

/-!
# Move the second target back along the representative of the first comparison
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {F V W R G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup R] [Module F R] [Group G]
open Blocks.Sections
variable (A : Strip F G V W) (ha : Coherent A)
    (x y : R →ₗ[F] V) (b t : W →ₗ[F] V)
variable (c : GeneratorCoset G)
    (hc : c.solutions = labels (coverOf A.left) x.range y.range)

include hc in
theorem strip_rep : A.left.subspaces.act x.range c.rep = y.range := by
  change c.rep ∈ labels (coverOf A.left) x.range y.range
  rw [← hc]
  exact mem_rightSet_self _ _

include hc in
theorem strip_aligned (g : Tail.group c) :
    g.val*c.rep ∈ labels (coverOf A.left) x.range y.range := by
  rw [← hc,GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
  exact g.property

include hc in
theorem strip_stable (g : Tail.group c) :
    A.left.subspaces.act x.range g.val = x.range := by
  have he : A.left.subspaces.act x.range (g.val*c.rep) = y.range :=
    strip_aligned A x y c hc g
  rw [RightAction.act_mul,RightAction.act_eq_iff,← strip_rep A x y c hc,
    RightAction.act_inv] at he
  exact he.symm

include hc ha in
theorem strip_residual [FiniteDimensional F R] (g : Tail.group c) :
    g.val*c.rep ∈ stripLabels A x y b t ↔
    runStrip A t c.rep⁻¹ - runStrip A b g.val ∈ freeSpace W x.range := by
  rw [strip_test,and_iff_right (strip_aligned A x y c hc g),
    ← free_map_iff A ha x.range c.rep,strip_rep A x y c hc]
  have he : runStrip A (runStrip A t c.rep⁻¹) c.rep = t :=
    (stripAction A ha).inv_act t c.rep
  have hdiff (a d : W →ₗ[F] V) :
      trailing A c.rep (a-d) = runStrip A a c.rep - runStrip A d c.rep := by
    rw [map_sub,runStrip,runStrip,add_sub_add_right_eq_sub]
  rw [hdiff,he,← ha.mul]

def subLinear : LinearRight F (Tail.group c) (W →ₗ[F] V) where
  act g := trailing A g.val
  act_one := (stripLinear A ha).act_one
  act_mul g h := (stripLinear A ha).act_mul g.val h.val

include hc in
theorem free_stable : (subLinear A ha c).Stable (freeSpace W x.range) := by
  intro g
  have le (h : Tail.group c) :
      (subLinear A ha c).subspaces.act (freeSpace W x.range) h ≤ freeSpace W x.range := by
    rintro _ ⟨v,hv,rfl⟩
    have he := free_map A x.range h.val hv
    rwa [strip_stable A x y c hc h] at he
  apply le_antisymm (le g)
  have he := Submodule.map_mono (f := (subLinear A ha c).act g) (le g⁻¹)
  exact ((subLinear A ha c).subspaces.inv_act (freeSpace W x.range) g).ge.trans he

end Cut

end Mixed
end GI.LogSquared.Positions
end

