module

public import GITheory.Group.Geck.Translate

@[expose] public section

/-!
# The action of the additive root group

The coefficients on a string satisfy the addition law one row at a
time. Invertibility and a full family of linear automorphisms follow.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} (i : b.support) (E : Type*) [Field E]
open Matrix
open scoped Classical
variable [Fintype ι]
variable {E} [P.IsReduced]

private theorem translate_add (a c : E) (x : Index b → E) (k : ι) (hk : k ≠ i.val) :
    translate i (a+c) x k = translate i a (step i c x) k := by
  let t := prev P i
  have hb := bot_le_three P i k
  by_cases h0 : P.chainBotCoeff i k = 0
  · simp [translate,step,h0,hk]
  have hp := Nat.pos_of_ne_zero h0
  have h1 : P.chainBotCoeff i k = P.chainBotCoeff i (t k) + 1 := bot_prev hp
  have hn1 : t k ≠ i.val := prev_ne hp
  by_cases h0' : P.chainBotCoeff i (t k) = 0
  · have h1' : P.chainBotCoeff i k = 1 := by omega
    dsimp only [t] at h0' hn1
    simp [translate,step,h0',h1',hk,hn1,Nat.choose]
    ring
  have hp' := Nat.pos_of_ne_zero h0'
  have h2 : P.chainBotCoeff i (t k) = P.chainBotCoeff i (t (t k)) + 1 := bot_prev hp'
  have hn2 : t (t k) ≠ i.val := prev_ne hp'
  by_cases h0'' : P.chainBotCoeff i (t (t k)) = 0
  · have h1' : P.chainBotCoeff i k = 2 := by omega
    have h2' : P.chainBotCoeff i (t k) = 1 := by omega
    dsimp only [t] at h0'' h2' hn1 hn2
    simp [translate,step,h0'',h1',h2',hk,hn1,hn2,Nat.choose]
    ring
  have hp'' := Nat.pos_of_ne_zero h0''
  have h3 : P.chainBotCoeff i (t (t k)) = P.chainBotCoeff i (t (t (t k))) + 1 :=
    bot_prev hp''
  have hn3 : t (t (t k)) ≠ i.val := prev_ne hp''
  have h1' : P.chainBotCoeff i k = 3 := by omega
  have h2' : P.chainBotCoeff i (t k) = 2 := by omega
  have h3' : P.chainBotCoeff i (t (t k)) = 1 := by omega
  have h4' : P.chainBotCoeff i (t (t (t k))) = 0 := by omega
  dsimp only [t] at h2' h3' h4' hn1 hn2 hn3
  simp [translate,step,h1',h2',h3',h4',hk,hn1,hn2,hn3,Nat.choose]
  ring

theorem step_add (a c : E) (x : Index b → E) :
    step i (a+c) x = step i a (step i c x) := by
  funext k
  cases k with
  | inl j =>
    by_cases hj : j = i
    · subst j
      rw [step,step,step_opposite,step]
      simp only [ite_true]
      ring
    · simp [step,hj]
  | inr k =>
    by_cases hk : k = i.val
    · subst k
      rw [step,step,step_opposite,total_step,step]
      simp only [ite_true]
      ring
    · simpa only [step,show (k = i.val) = False from eq_false hk,ite_false]
        using translate_add i a c x k hk

def positive (a : E) : (Index b → E) ≃ₗ[E] (Index b → E) where
  toFun := step i a
  map_add' := step_linear_add i a
  map_smul' c x := step_linear_smul i a c x
  invFun := step i (-a)
  left_inv x := by rw [← step_add,neg_add_cancel,step_zero]
  right_inv x := by rw [← step_add,add_neg_cancel,step_zero]

theorem positive_add (a c : E) : positive i (a+c) = positive i a * positive i c :=
  LinearEquiv.ext (step_add i a c)

end GI.Geck
end
