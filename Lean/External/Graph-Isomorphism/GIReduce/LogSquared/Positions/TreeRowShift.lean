module

public import GIReduce.LogSquared.Positions.TreeFullPull

@[expose] public section

/-!
# Restore the ordered pair as a short coset in the common group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {G I : Type} [Group G] (W : RightAction G I) (P : G → I → Prop)

def ordered (i j : I) := {g | W.act i g = j ∧ P g i}

variable (i : I) (t : G)

theorem shifted_iff (g : G) :
    g ∈ (fun h : W.stabilizer i => h.val*t) '' {h | P (h.val*t) i} ↔
      g ∈ ordered W P i (W.act i t) := by
  constructor
  · rintro ⟨h,hp,rfl⟩
    exact ⟨by rw [W.act_mul,(RightAction.mem_stabilizer _ _ _).mp h.property],hp⟩
  · rintro ⟨he,hp⟩
    have hs : g*t⁻¹ ∈ W.stabilizer i := by
      rw [RightAction.mem_stabilizer,W.act_mul,he,W.act_inv]
    exact ⟨⟨_,hs⟩,show P (g*t⁻¹*t) i by rwa [inv_mul_cancel_right],inv_mul_cancel_right _ _⟩

def shiftRow [Finite G] (r : Stack.Reply {h : W.stabilizer i | P (h.val*t) i}) :
    Stack.Reply (ordered W P i (W.act i t)) where
  answer := Dispatch.Result.shift (W.stabilizer i).subtype t r.answer
  sound := by
    rw [Dispatch.Result.shift_exact,r.sound]
    exact Set.ext (shifted_iff W P i t)
  short := by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [List.length_map]
    exact (r.short v hv).trans (Subgroup.card_le_card_group _)

end Batch

end Mixed
end GI.LogSquared.Positions
end

