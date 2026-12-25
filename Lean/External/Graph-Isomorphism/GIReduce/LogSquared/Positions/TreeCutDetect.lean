module

public import GIReduce.LogSquared.Positions.TreeCutAxisSolve
public import GIReduce.Vector.Affine.Search.Visible
public import GIReduce.Vector.Affine.Principal

@[expose] public section

/-!
# A silent intersection forces a pure translation subgroup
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

open GI.Vector.Affine
open scoped commutatorElement
variable [Finite G] [Finite V] (hs : E.linear.Simple)
    (hn : ¬ Principal E.linear E.delta)

include hs hn in
theorem detects (A B : Subgroup G) [A.Normal] [B.Normal]
    (silent : Silent E.linear E.delta (A ⊓ B)) :
    Kills E.linear A ∨ Kills E.linear B := by
  by_contra! h
  apply noncommuting E.law hn (noFixed hs h.1) (semisimple_normal hs B) (noFixed hs h.2)
  apply silent.commutes E.law
  intro a ha b hb
  rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.commutator_le_inf A B (Subgroup.commutator_mem_commutator ha hb))

omit [Finite G] [Finite V] in
theorem simple_linear
    (h : InnerIrreducible (projective (genuine E.linear)) (MonoidHom.id G)) :
    E.linear.Simple := by
  intro U hu
  exact h U fun g x hx => hu g ⟨x,hx,rfl⟩

omit [Finite G] [Finite V] in
theorem silent_bot : Silent E.linear E.delta ⊥ := by
  constructor
  · intro g hg v
    rw [Subgroup.mem_bot.mp hg,E.linear.act_one]
  · intro g hg
    rw [Subgroup.mem_bot.mp hg,E.linear.cocycle_one _ E.law]

end Cut

end Mixed
end GI.LogSquared.Positions
end

