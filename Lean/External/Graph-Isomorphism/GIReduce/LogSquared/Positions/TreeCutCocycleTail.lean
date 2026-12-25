module

public import GIReduce.LogSquared.Positions.TreeCutCocycle

@[expose] public section

/-!
# The residual cocycle takes values in the cut on the returned subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (E : Equation F G V) {B : Submodule F V} (hb : E.linear.Stable B)
open GI.LogSquared.Classical.Natural

variable (c : GeneratorCoset G) (hc : c.solutions = fibre (projected E hb))

include hc in
theorem contained (g : Tail.group c) : E.delta g.val ∈ B := by
  have hg : g.val*c.rep ∈ fibre (projected E hb) := by
    rw [← hc,GeneratorCoset.solutions,mem_rightSet,mul_inv_cancel_right]
    exact g.property
  let D := projected E hb
  have he : (action D).act 0 (g.val*c.rep) = (action D).act 0 c.rep := by
    rw [at_zero,at_zero]
    exact Eq.trans (show D.delta _ = D.target from hg) (carries E hb c hc).symm
  rw [RightAction.act_mul] at he
  apply (Submodule.Quotient.mk_eq_zero B).mp
  change D.delta g.val = 0
  rw [← at_zero]
  exact ((action D).actEquiv c.rep).injective he

def tailEquation : Equation F (Tail.group c) B where
  linear := (E.linear.subaction B hb).comap (Tail.group c).subtype
  delta g := ⟨_,contained E hb c hc g⟩
  law g h := Subtype.ext (E.law g.val h.val)
  target := ⟨_,pulled E hb c hc⟩

theorem tail_eq :
    fibre (tailEquation E hb c hc) = Tail.smaller c (action E) 0 E.target := by
  ext g
  change (tailEquation E hb c hc).delta g = (tailEquation E hb c hc).target ↔
    (action E).act 0 g.val = (action E).act E.target c.rep⁻¹
  rw [at_zero]
  exact Subtype.ext_iff

def affineRestore [Finite G] (r : Stack.Reply (fibre (tailEquation E hb c hc))) :
    Stack.Reply (fibre E) := by
  have needed : ∀ g, (action E).act 0 g = E.target → g ∈ c.solutions := by
    intro g hg
    rw [at_zero] at hg
    rw [hc]
    exact projects E hb hg
  let a := Tail.restore c (action E) 0 E.target needed
    ⟨r.answer,r.sound.trans (tail_eq E hb c hc),r.short⟩
  exact ⟨a.answer,a.sound.trans (orbit E).symm,a.short⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

