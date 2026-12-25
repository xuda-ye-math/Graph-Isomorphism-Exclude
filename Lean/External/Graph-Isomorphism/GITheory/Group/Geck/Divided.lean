module

public import GITheory.Group.Geck.Derivative

@[expose] public section

/-!
# Divided powers of the Geck matrix

The defining identities hold in every characteristic. The operators
themselves were defined using integer binomial coefficients, so these
identities are never used to divide by a field element.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} (i : b.support) (E : Type*) [Field E]
open Matrix
open scoped Classical
variable [Fintype ι] [P.IsReduced]
variable {E}

private theorem choose {p q : ℕ} (hp : p = q+1) (r : ℕ) :
    (p : E) * (q.choose r : E) = ((r+1 : ℕ) : E) * (p.choose (r+1) : E) := by
  rw [hp,mul_comm (((r+1 : ℕ) : E)),← Nat.cast_mul,← Nat.cast_mul,Nat.add_one_mul_choose_eq]

theorem raise_raise (x : Index b → E) : raise i (raise i x) = (2:E) • second i x := by
  funext k
  cases k with
  | inl j => simp [raise_left,derivative_opposite,second]
  | inr k =>
    by_cases hk : k = i.val
    · subst k; simp [derivative_at,derivative_total,second]
    rw [derivative_away i _ hk,Pi.smul_apply,smul_eq_mul]
    by_cases hp : 0 < P.chainBotCoeff i k
    · rw [derivative_away i _ (prev_ne hp),← mul_assoc]
      have hc := choose (E := E) (bot_prev hp) 1
      norm_num at hc
      rw [hc,mul_assoc]
      simp [second,hk]
    · simp [second,hk,Nat.eq_zero_of_not_pos hp]

theorem raise_second (x : Index b → E) : raise i (second i x) = (3:E) • third i x := by
  funext k
  cases k with
  | inl j =>
    have hz : second i x (.inr (P.reflectionPerm i i)) = 0 := by
      simp [second,opposite,bot_opposite,-chainBotCoeff_reflectionPerm_right]
    simp [third,raise_left,hz]
  | inr k =>
    by_cases hk : k = i.val
    · subst k; simp [derivative_at,total,second,third]
    rw [derivative_away i _ hk,Pi.smul_apply,smul_eq_mul]
    by_cases hp : 0 < P.chainBotCoeff i k
    · have hc := choose (E := E) (bot_prev hp) 2
      norm_num at hc
      simp only [second,show (prev P i k = i.val) = False from eq_false (prev_ne hp),
        ite_false,third]
      rw [← mul_assoc,hc,mul_assoc]
    · simp [third,Nat.eq_zero_of_not_pos hp]

theorem raise_third (x : Index b → E) : raise i (third i x) = 0 := by
  funext k
  cases k with
  | inl j =>
    have hz : third i x (.inr (P.reflectionPerm i i)) = 0 := by
      simp [third,bot_opposite,-chainBotCoeff_reflectionPerm_right]
    simp [raise_left,hz]
  | inr k =>
    by_cases hk : k = i.val
    · subst k; simp [derivative_at,total,third]
    rw [derivative_away i _ hk]
    by_cases hp : 0 < P.chainBotCoeff i k
    · have ht : P.chainBotCoeff i (prev P i k) < 3 := by
        have := bot_prev hp
        have := bot_le_three P i k
        omega
      simp [third,Nat.choose_eq_zero_of_lt ht]
    · simp [Nat.eq_zero_of_not_pos hp]

theorem raise_cube (x : Index b → E) :
    raise i (raise i (raise i x)) = (6:E) • third i x := by
  have hs (c : E) (y : Index b → E) : raise i (c • y) = c • raise i y :=
    Matrix.mulVec_smul _ _ _
  rw [raise_raise i x,hs,raise_second,smul_smul]
  norm_num

end GI.Geck
end
