module

public import GITheory.LogSquared.Positions.ScalarAction

@[expose] public section

/-!
# The central quotient is bounded by the dimension over the commuting field
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Test
variable {E V T : Type} [Field E] [AddCommGroup V] [Module E V] [Group T]
    {J : Subgroup (V ≃ₗ[E] V)} {n : ℕ}

open GI.Linear
variable [Finite V] {A F : Subgroup J} [A.Normal] (h : Linear.Core A F)
    (hj : Linear.Primitive J)
include h hj

theorem scalar_degree :
    Nat.card (F ⧸ A.subgroupOf F) ≤ (finrank (scalars J) V)^2 := by
  let _ : Field (scalars J) := (schur hj.1).toField
  let _ : Module.Finite (scalars J) V := Module.Finite.of_finite
  let D := F ⧸ A.subgroupOf F
  let _ := Fintype.ofFinite D
  let g : D → F := fun i => i.out
  have hi : LinearIndependent (scalars J) (fun i => whole (g i).val) := by
    apply linearIndependent_iff'.mpr
    intro s c he i hi
    have hsum := scalar_sum (fun j => (g j).val) s c (by
      intro x
      have e := DFunLike.congr_fun he x
      rw [LinearMap.sum_apply] at e
      exact e)
    have hs := independent_of_separation (fun j => Linear.Core.weight (g j)) (by
      intro j k hjk
      have hn : (g j : F ⧸ A.subgroupOf F) ≠ (g k : F ⧸ A.subgroupOf F) :=
        fun e => hjk ((Quotient.out_eq j).symm.trans (e.trans (Quotient.out_eq k)))
      obtain ⟨f,hf,hk,hj⟩ := h.separator hj hn
      exact ⟨f,fun l => hf (g l),hk,hj⟩) s
      (fun j => (c j).val * op J (g j).val)
      (fun j => scalar_weight _ _) hsum i hi
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (g i).val.val.surjective x
    exact DFunLike.congr_fun hs v
  have hc := hi.fintype_card_le_finrank
  rw [Nat.card_eq_fintype_card,pow_two,← Module.finrank_linearMap (scalars J) (scalars J) V V]
  exact hc

end Test

end GI.LogSquared.Positions
end

