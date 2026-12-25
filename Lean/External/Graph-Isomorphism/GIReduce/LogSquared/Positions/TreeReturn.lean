module

public import GIReduce.LogSquared.Positions.TreeRelax

@[expose] public section

/-!
# Restoring just the relaxed coset without assuming separation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
namespace Batch
variable {F V C S : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (K : Subgroup S) (x y : V)

variable {R K x y} [K.Normal] (q : Success R K x y)
    (E : R.Corrections ⊤ (R.orbitSpan K x)) (Y : Subgroup S) [Y.Normal]
    {I : Type} (W : RightAction (sourceGroup R K x) I)

abbrev Success.tests := rowSet E Y W (outsideSource R K x) q.inside

def Success.relaxed : Set S :=
  (fun h => (sourceGroup R K x).subtype h * q.tail) '' q.tests E Y W

theorem Success.contained : mixedSet R.action C x y ⊆ q.relaxed E Y W := by
  rw [← q.restore_set]
  exact Set.image_mono (fun {h} hh => solution_rowTest E Y W _ _ h (q.restrict_hit E h hh))

theorem Success.closed : TernaryClosed (q.relaxed E Y W) := by
  rintro _ _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩ ⟨k,hk,rfl⟩
  refine ⟨_,rowSet_closed E Y W _ _ hg hh hk,?_⟩
  simp only [map_mul,map_inv,mul_inv_rev]
  group

variable [Finite S]

def Success.restoreRows (r : Stack.Reply (q.tests E Y W)) :
    Stack.Reply (q.relaxed E Y W) where
  answer := Dispatch.Result.shift (sourceGroup R K x).subtype q.tail r.answer
  sound := by rw [Dispatch.Result.shift_exact,r.sound]; rfl
  short := by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [List.length_map]
    exact (r.short v hv).trans (Subgroup.card_le_card_group _)

end Batch

end Mixed
end GI.LogSquared.Positions
end

