module

public import GITheory.Group.Height.Outer.Geck.Weyl.Action

@[expose] public section

/-!
# The Weyl permutation and the diagonal torus

On each root row the sign is the parity of the distance from the top
of the string. The two exceptional rows have positive sign. Multiplying
by the inverse of the unit Weyl word cancels the signed permutation.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} (i : b.support) {E : Type*} [Field E]

theorem weyl_root (c : Eˣ) (x : Index b → E) (k : ι) :
    weyl i c x (.inr k) =
      c.val ^ (P.pairing k i) * ((-1:E) ^ P.chainTopCoeff i k *
        x (.inr (P.reflectionPerm i k))) := by
  by_cases hk : k = i.val
  · subst k
    have ht : P.chainTopCoeff i i = 0 := by
      rw [← P.chainBotCoeff_reflectionPerm_right]
      exact bot_opposite P i
    rw [weyl_axis,P.pairing_same,ht,pow_zero,one_mul]
    norm_num
  by_cases ho : k = P.reflectionPerm i i
  · subst k
    rw [weyl_other,reflect,P.pairing_same,P.chainTopCoeff_reflectionPerm_right,bot_self,
      pow_zero,one_mul,P.reflectionPerm_involutive,zpow_neg,inv_pow]
    norm_num
  have hi : LinearIndependent ℤ ![P.root i,P.root k] := by
    apply IsReduced.linearIndependent P (Ne.symm hk)
    intro he
    apply ho
    apply P.root.injective
    rw [P.root_reflectionPerm,P.reflection_apply_self,he,neg_neg]
  obtain ⟨r,hr,hp,hq⟩ := rootString_exists hi
  have hw : (P.chainBotCoeff i k : ℤ) - P.chainTopCoeff i k = P.pairing k i :=
    (P.chainBotCoeff_sub_chainTopCoeff hi).trans (P.algebraMap_pairingIn ℤ k i)
  have h := hr.weyl_at (i := i) (Nat.le_add_right _ _) c x
  rwa [hp,Nat.add_sub_cancel_left,hq,hw] at h

theorem weyl_sign (x : Index b → E) (k : ι) :
    weyl i 1 x (.inr k) = (-1:E) ^ P.chainTopCoeff i k * x (.inr (P.reflectionPerm i k)) := by
  rw [weyl_root,Units.val_one,one_zpow,one_mul]

variable (E) in
theorem weyl_right (k : ι) :
    ∃ s : E, s ≠ 0 ∧ ∀ x : Index b → E,
      weyl i 1 x (.inr k) = s * x (.inr (P.reflectionPerm i k)) :=
  ⟨(-1:E) ^ P.chainTopCoeff i k,by simp,fun x => weyl_sign i x k⟩

theorem torus_right (c : Eˣ) (x : Index b → E) (k : ι) :
    torus i c x (.inr k) = c.val ^ (P.pairing k i) * x (.inr k) := by
  rw [torus,mul_apply_eq_comp,weyl_root,← weyl_sign i,← mul_apply_eq_comp,
    weyl_one_neg_one]
  rfl

end GI.Geck.Bruhat
