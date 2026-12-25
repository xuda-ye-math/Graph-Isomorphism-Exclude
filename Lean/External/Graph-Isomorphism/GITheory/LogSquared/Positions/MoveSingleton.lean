module

public import GITheory.LogSquared.Positions.MoveAssembly
public import GITheory.LogSquared.Models.Small
public import GITheory.Group.Height.Proper.Power

@[expose] public section

/-!
# Bounded generation and prices for exceptional and sporadic factors
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Family
open GI.Simple GI.LogSquared.Models

def cap := orderPower

theorem large_cap : 20282 ≤ cap :=
  le_trans (by decide : 20282 ≤ 2*248^2) (le_max_left _ _)

variable {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem center_id : (MonoidHom.id T).ker = center T := by
  ext x
  change x = 1 ↔ _
  constructor
  · rintro rfl; exact one_mem _
  intro hx
  apply Simple.conj_injective
  ext y
  rw [MulAut.conj_apply,← mem_center_iff.mp hx y,mul_inv_cancel_right,map_one]
  rfl

def alone : Blocks T (fun _ : Fin 1 => T) (fun _ => T) where
  put _ := MonoidHom.id T
  faithful _ := injective_id
  commute := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  read _ := MonoidHom.id T
  onto _ := surjective_id
  central _ := center_id

variable [Finite T]

theorem singleton (h : Cheap T) (hs : Blocks.Short (⊤ : Subgroup T) cap) :
    Nonempty (Family T cap cap) := by
  refine ⟨⟨1,by decide,T,T,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,alone,?_,hs,?_⟩⟩
  · intro i k
    refine ⟨1,Equiv.refl _,Subsingleton.elim _ _,?_⟩
    intro j
    exact mem_normalizer_iff_map_conj_eq.mp (one_mem _)
  rw [one_pow,mul_one,mul_comm]
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact (h (embeds_minIndex T)).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

theorem exceptional_case (h : ExceptionalModel T) : Nonempty (Family T cap cap) := by
  obtain ⟨s,hs,hl⟩ := h.generators
  exact singleton (Models.exceptional h) ⟨s,hs,hl.trans large_cap⟩

theorem sporadic_case (h : CFSG.Sporadic T) : Nonempty (Family T cap cap) := by
  apply singleton (Models.sporadic h)
  exact log_generators (h.order.trans (CFSG.Scale.order_le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _))))

end Family
end Movement

end GI.LogSquared.Positions
end

