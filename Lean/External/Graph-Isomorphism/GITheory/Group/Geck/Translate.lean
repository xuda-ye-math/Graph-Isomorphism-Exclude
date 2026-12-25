module

public import GITheory.Group.Geck.Predecessor
public import GITheory.Group.Geck.Rows

@[expose] public section

/-!
# The upper Chevalley transformations on all root strings

The coefficients are the integral binomial coefficients of the
divided powers. A string has at most four positions, so no term
beyond the third power is needed.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} (i : b.support) (E : Type*) [Field E]
open Matrix
open scoped Classical
variable [Fintype ι]
variable {E}

def total (x : Index b → E) : E :=
  ∑ j : b.support, (↑|b.cartanMatrix i j| : E) * x (.inl j)

def translate (a : E) (x : Index b → E) (k : ι) : E :=
  let p := P.chainBotCoeff i k
  let t := prev P i
  x (.inr k) + a * (p * x (.inr (t k))) +
    a^2 * (p.choose 2 * x (.inr (t (t k)))) +
    a^3 * (p.choose 3 * x (.inr (t (t (t k)))))

def step (a : E) (x : Index b → E) : Index b → E
  | .inl j => if j = i then x (.inl i) + a * x (.inr (P.reflectionPerm i i)) else x (.inl j)
  | .inr k =>
    if k = i.val then x (.inr i) + a * total i x + a^2 * x (.inr (P.reflectionPerm i i))
    else translate i a x k

theorem total_step (a : E) (x : Index b → E) :
    total i (step i a x) = total i x + 2 * a * x (.inr (P.reflectionPerm i i)) := by
  have ht : 2 * a * x (.inr (P.reflectionPerm i i)) =
      ∑ j : b.support, if i = j then 2 * a * x (.inr (P.reflectionPerm i i)) else 0 :=
    (Fintype.sum_ite_eq i (fun _ => 2 * a * x (.inr (P.reflectionPerm i i)))).symm
  unfold total
  rw [ht,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j; norm_num [step]; ring
  · simp [step,hj,Ne.symm hj]

theorem step_opposite (a : E) (x : Index b → E) :
    step i a x (.inr (P.reflectionPerm i i)) = x (.inr (P.reflectionPerm i i)) := by
  simp [step,opposite,translate,bot_opposite,-chainBotCoeff_reflectionPerm_right]

theorem step_zero (x : Index b → E) : step i 0 x = x := by
  funext k
  cases k <;> simp [step,translate] <;> rintro rfl <;> rfl

theorem step_linear_add (a : E) (x y : Index b → E) :
    step i a (x+y) = step i a x + step i a y := by
  funext k
  cases k <;> simp only [step,Pi.add_apply,translate,total,mul_add,Finset.sum_add_distrib] <;>
    split <;> ring

theorem step_linear_smul (a c : E) (x : Index b → E) :
    step i a (c • x) = c • step i a x := by
  have ht : total i (c • x) = c * total i x := by
    unfold total
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_left_comm]
  funext k
  cases k <;> simp only [step,Pi.smul_apply,smul_eq_mul,translate,ht] <;> split <;> ring

end GI.Geck
end
