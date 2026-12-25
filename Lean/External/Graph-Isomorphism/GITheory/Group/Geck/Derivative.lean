module

public import GITheory.Group.Geck.Action

@[expose] public section

/-!
# Matrix coefficients for arbitrary string lengths

The linear term of each upper transformation is the actual
integral matrix reduced to the field, including on short roots.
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

theorem raise_entry (k j : ι) : GeckConstruction.e i (.inr k) (.inr j) =
    if j = prev P i k then (P.chainBotCoeff i k : ℤ) else 0 := by
  simp only [GeckConstruction.e,fromBlocks_apply₂₂,of_apply]
  split
  next he => simp [prev_of_add he,bot_of_add he]
  next he =>
    by_cases hj : j = prev P i k
    · have h0 : P.chainBotCoeff i k = 0 := by
        by_contra hn
        rw [hj] at he
        exact he (prev_spec (Nat.pos_of_ne_zero hn))
      simp [h0]
    · simp [hj]

theorem derivative (x : Index b → E) (k : ι) :
    raise i x (.inr k) =
      (if k = i.val then total i x else 0) +
      P.chainBotCoeff i k * x (.inr (prev P i k)) := by
  simp only [raise,mulVec_apply,dotProduct,Fintype.sum_sum_type,Matrix.row_apply,
    Matrix.map_apply,raise_entry]
  congr 1
  · by_cases hk : k = i.val <;> simp [GeckConstruction.e,hk,total]
  · simp [ite_mul]

theorem derivative_at (x : Index b → E) :
    raise i x (.inr i) = total i x := by simp [derivative]

theorem derivative_away (x : Index b → E) {k : ι} (hk : k ≠ i.val) :
    raise i x (.inr k) = P.chainBotCoeff i k * x (.inr (prev P i k)) := by
  simp [derivative,hk]

theorem derivative_opposite (x : Index b → E) :
    raise i x (.inr (P.reflectionPerm i i)) = 0 := by
  rw [derivative_away i x (opposite P _),bot_opposite,Nat.cast_zero,zero_mul]

omit [P.IsReduced] in
theorem derivative_total (x : Index b → E) :
    total i (raise i x) = 2 * x (.inr (P.reflectionPerm i i)) := by
  simp [total,raise_left,mul_ite]

def second (x : Index b → E) : Index b → E
  | .inl _ => 0
  | .inr k =>
      if k = i.val then x (.inr (P.reflectionPerm i i))
      else (P.chainBotCoeff i k).choose 2 * x (.inr (prev P i (prev P i k)))

def third (x : Index b → E) : Index b → E
  | .inl _ => 0
  | .inr k =>
      (P.chainBotCoeff i k).choose 3 * x (.inr (prev P i (prev P i (prev P i k))))

theorem expansion (a : E) (x : Index b → E) :
    positive i a x = x + a • raise i x + a^2 • second i x + a^3 • third i x := by
  change step i a x = _
  funext j
  cases j with
  | inl j =>
    by_cases hj : j = i
    · subst j; simp [step,raise_left,second,third]
    · simp [step,raise_left,second,third,hj]
  | inr k =>
    by_cases hk : k = i.val
    · subst k; simp [step,derivative_at,second,third]
    · simp [step,derivative_away i x hk,second,third,translate,hk]

end GI.Geck
end
