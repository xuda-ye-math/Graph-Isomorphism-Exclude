module

public import GITheory.Group.Height.Outer.Geck.Weyl.Basic
public import GITheory.Group.Height.Outer.Geck.Weyl.Polynomial
public import GITheory.Group.Height.Outer.Geck.Weyl.String

@[expose] public section

/-!
# Action of the Geck root operators on an entire string

Restricting the upper operator to the string gives the binomial
formula. The lower formula follows from the reversed string and the
Geck involution.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {i : b.support} {E : Type*} [Field E]
  {n p : ℕ} {r : ℕ → ι}

theorem RootString.prev_at (h : RootString P i n r) (hp : p ≤ n) :
    prev P i (r p) = r (p-1) := by
  cases p with
  | zero =>
    have he := h.bot 0 hp
    unfold prev
    split
    next ha =>
      have := bot_of_add ha.choose_spec
      omega
    next => rfl
  | succ p => exact prev_of_add (h.along p hp)

theorem RootString.positive_at (h : RootString P i n r) (hp : p ≤ n)
    (a : E) (x : Index b → E) :
    positive i a x (.inr (r p)) = binomialStep a p (fun t => x (.inr (r t))) := by
  have hne : r p ≠ i.val := (((IsReduced.linearIndependent_iff P).mp (h.independent p hp)).1).symm
  change step i a x (.inr (r p)) = _
  simp only [step,ite_eq_right hne,translate,h.bot p hp,h.prev_at hp,
    h.prev_at (show p-1 ≤ n by omega),h.prev_at (show p-1-1 ≤ n by omega),binomialStep]
  rw [Nat.sub_sub,Nat.sub_sub]

theorem RootString.negative_at (h : RootString P i n r) (hp : p ≤ n)
    (a : E) (x : Index b → E) :
    negative i a x (.inr (r p)) =
      binomialStep a (n-p) (fun t => x (.inr (r (n-t)))) := by
  have he := h.reverse.positive_at (Nat.sub_le n p) a (flip b E x)
  rw [show n-(n-p) = p by omega] at he
  rw [negative,mul_apply_eq_comp,mul_apply_eq_comp,flip_right,he]
  apply binomialStep_congr
  intro t _
  rw [flip_right]
  exact congrArg (fun k => x (.inr k)) (P.indexNeg.neg_neg _)

theorem RootString.weyl_at (h : RootString P i n r) (hp : p ≤ n)
    (c : Eˣ) (x : Index b → E) :
    weyl i c x (.inr (r p)) =
      c.val ^ ((p : ℤ) - (↑(n-p) : ℤ)) * ((-1:E) ^ (n-p) * x (.inr (r (n-p)))) := by
  rw [weyl,mul_apply_eq_comp,mul_apply_eq_comp,h.positive_at hp]
  refine Eq.trans ?_ (binomialStep_weyl c (fun t => x (.inr (r t))) hp h.bound)
  apply binomialStep_congr
  intro j hj
  rw [h.negative_at (hj.trans hp)]
  apply binomialStep_congr
  intro t _
  exact h.positive_at (Nat.sub_le n t) c.val x

end GI.Geck.Bruhat
