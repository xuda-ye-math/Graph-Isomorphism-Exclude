module

public import GIReduce.LogSquared.Positions.TreePassiveSolve

@[expose] public section

/-!
# Translate a necessary coset to its own subgroup and use only separation there
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {F V C S I : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {m : ℕ} (a : Basis (Fin m) F C) (x y : V)
    (c : GeneratorCoset S) (hc : mixedSet R.action C x y ⊆ c.solutions)
    [Fintype I] (A : Named (listGroup c.generators) I)
    (N : Subgroup (listGroup c.generators)) (t : ℕ)

def Separated : Prop :=
  ∀ H : Subgroup (listGroup c.generators), H ≤ N → A.eligible t H →
    ∀ g ∈ H, g.val ∈ mixedSet R.action C x x

variable (he : Separated R x c A N t)

include he a in
theorem invariant : ∀ z ∈ join A N t, ∀ g, z*g ∈ Chart.residualSet R x y c ↔
    g ∈ Chart.residualSet R x y c := by
  have hl : join A N t ≤ (R.action.subspaces.stabilizer (rowSpan F (cyclicRows a x))).comap
      (listGroup c.generators).subtype := by
    refine (join_le _ _ _).mpr fun H hN hH g hg => ?_
    have hv := he H hN hH g hg
    rw [mixedSet_eq R.action a R.commutes] at hv
    exact hv
  intro z hz g
  have hx : R.action.subspaces.act (rowSpan F (cyclicRows a x)) z.val =
      rowSpan F (cyclicRows a x) := hl hz
  simp only [Chart.residualSet,Set.mem_ofPred_eq,Subgroup.coe_mul,mixedSet_eq R.action a R.commutes,
    RightAction.act_mul,hx]

include hc in
def restore [Finite S] (q : Stack.Reply (Chart.residualSet R x y c)) :
    Stack.Reply (mixedSet R.action C x y) where
  answer := Dispatch.Result.shift (listGroup c.generators).subtype c.rep q.answer
  sound := by
    rw [Dispatch.Result.shift_exact,q.sound]
    ext g
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (Batch.shifted R x y c.rep 1 z.val).mpr hz
    · intro hg
      refine ⟨⟨g*c.rep⁻¹,hc hg⟩,(Batch.shifted R x y c.rep 1 (g*c.rep⁻¹)).mp ?_,
        inv_mul_cancel_right _ _⟩
      rwa [inv_mul_cancel_right]
  short := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hd
    rw [List.length_map]
    exact (q.short z hz).trans (Subgroup.card_le_card_group _)

end Passive

end Mixed
end GI.LogSquared.Positions
end

