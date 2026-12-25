module

public import GIReduce.LogSquared.Tables.CornerSize

@[expose] public section

/-!
# A successful tuple of length at most the dimension, including a zero retained block
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Models GI.LogSquared.Dense Matrix
open scoped MatrixGroups

variable {F : Type} [Field F] {m k n B E r : ℕ}

variable [Finite F] [DecidableEq F] (τ : RightAction SL(m,F) (Fin n)) (i : Fin n)

theorem paired_witness (hw : (Nat.card F^m)^2 ≤ B) (hn : B < n) (hr : 40008 ≤ r) :
    ∃ xs : List (PairSpace F m), xs.length ≤ m ∧ Good τ i (paired F m) xs B (n^r) := by
  obtain ⟨k,hk,P,hp,hc⟩ := Linear.core_exists τ i
  choose f ht hf using hp
  have hv : Nat.card F^m ≤ B := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hw
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have he := (hf a).symm.trans ((congrArg Subtype.val hab).trans (hf b))
    simpa only [corner_extend] using congrArg (corner P) he
  refine ⟨markers (complementMatrix P),by simp [markers],
    good_of_product τ i _ _ f hi ?_ ht ?_ ?_⟩
  · intro y
    rw [markers_iff,hf]
    exact extended_fixed P _
  · exact (corner_count P).trans ((corner_capacity hk).trans (Nat.mul_le_mul_right _ hv))
  exact corner_budget hk (hv.trans hn.le) ((Service.stab_bound τ i).trans_eq (Nat.card_fin n)) hr hc

end GI.LogSquared.Star.Residual
