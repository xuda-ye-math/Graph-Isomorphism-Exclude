module

public import GITheory.LogSquared.Positions.MoveClassical

@[expose] public section

/-!
# The paired models for the orthogonal and unitary families
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Pack
open Matrix Equiv GI.ClassicalGroup
open scoped MatrixGroups
variable {F E T : Type} [Field F] [Field E] [Group T] {r n : ℕ}


open GI.Simple Family Module
variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem paired (h : PairedLinear.{0,0} T 4) : Nonempty (Family T cap cap) := by
  obtain ⟨k,_,K,Z,_,_,_,_,_,σ,G,q,hg,hq,hk,hz⟩ := h
  let V := ClassicalGroup.Space (Pair k) K Z
  let _ : Finite G := Finite.of_injective (fun g : G => g.val.toFun)
    (fun _ _ h => Subtype.ext (LinearEquiv.ext (congrFun h)))
  let _ := Module.Finite.of_finite (R := K) (M := V)
  let f := (ClassicalGroup.block (ι := Pair k) σ Z).codRestrict G hg
  have hf : Injective f := fun _ _ he => block_injective σ (congrArg Subtype.val he)
  let e : Fin (2*k) ≃ Pair k := Fintype.equivOfCardEq
    (by simp [Pair,two_mul])
  let w := SpecialLinearGroup.reindex K e
  have hp : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  apply window (by omega : 2 ≤ 2*k) (q.comp (f.comp w.toMonoidHom))
    (Models.pull_center q hk _ (hf.comp w.injective))
  have hv : Nat.card V ≤ Nat.card K ^ (k*8) := by
    rw [pow_mul]
    exact space_bound hz
  have hd : finrank K V ≤ k*8 := by
    apply (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := K))).mp
    rwa [← Module.natCard_eq_pow_finrank]
  have ho := Simple.linear_order (fun g : G => g.val.toLinearMap)
    (LinearEquiv.toLinearMap_injective.comp Subtype.val_injective) q hq
  refine ho.trans ((Nat.pow_le_pow_right (Nat.card_pos (α := V)) hd).trans
    ((Nat.pow_le_pow_left hv (k*8)).trans ?_))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right Nat.card_pos
  have he : k*8*(k*8) = 64*k^2 := by ring
  rw [he]
  exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 2)

theorem classical_case (h : ClassicalFamily T) : Nonempty (Family T cap cap) := by
  rcases h with h|h|h|h
  · exact linear h
  · exact symplectic h
  · exact h.root_or_paired.elim (fun u => root (u.mono (by decide))) paired
  exact h.root_or_paired.elim (fun u => root (u.mono (by decide))) paired

end Pack
end Movement

end GI.LogSquared.Positions
end

