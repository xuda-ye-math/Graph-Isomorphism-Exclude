module

public import GIReduce.LogSquared.Positions.StackRange
public import GIReduce.Position.Batches.Canonical

@[expose] public section

/-!
# Bases as injective maps and rank mismatches as immediate rejection
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module MulOpposite
namespace Stack
variable {F S V R : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [AddCommGroup R] [Module F R]

variable {k n : ℕ} {U W : Submodule F V} (b : Basis (Fin k) F U)
    (ρ : ProjectiveRight F S V)

def frame := U.subtype.comp b.equivFun.symm.toLinearMap

theorem frame_injective : Function.Injective (frame b) :=
  fun _ _ h => b.equivFun.symm.injective (Subtype.ext h)

theorem frame_range : (frame b).range = U := by
  rw [frame,LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr b.equivFun.symm.surjective),Submodule.range_subtype]

theorem label_set (c : Basis (Fin k) F W) :
    mixedSet (action (Fin k → F) ρ) (End F (Fin k → F)) (frame b) (frame c) =
    {g | U.map (ρ.act g).toLinearMap = W} := by
  rw [exact_set ρ _ _ (frame_injective b) (frame_injective c),frame_range,frame_range]

include b in
theorem rank_le (a : Basis (Fin n) F V) : k ≤ n := by
  let := Module.Finite.of_basis a
  have he := U.finrank_le
  rw [finrank_eq_card_basis b,finrank_eq_card_basis a,Fintype.card_fin,Fintype.card_fin] at he
  exact he

include b in
theorem different {m : ℕ} (c : Basis (Fin m) F W) (h : k ≠ m) :
    {g | U.map (ρ.act g).toLinearMap = W} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro g hg
  have he : U.map (ρ.act g).toLinearMap = W := hg
  have hf : finrank F U = finrank F W := by
    rw [← he]
    exact (LinearEquiv.finrank_eq ((ρ.act g).submoduleMap U))
  rw [finrank_eq_card_basis b,finrank_eq_card_basis c,Fintype.card_fin,Fintype.card_fin] at hf
  exact h hf

end Stack

end Mixed
end GI.LogSquared.Positions
end

