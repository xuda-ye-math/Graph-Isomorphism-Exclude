module

public import GITheory.Group.Wilson.Action.Roots

@[expose] public section

/-!
# Characters on the rotated root groups

Conjugating a torus element by the inverse turn replaces its two
parameters by the twist of the first divided by the second, and the
first. The simple characters after this transport give all sixteen.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] (τ : F ≃+* F)

def shifted : ℕ → Fˣ → Fˣ → Fˣ × Fˣ
  | 0, a, b => (a,b)
  | n+1, a, b => shifted n (image τ a / b) a

def shortChar (a b : Fˣ) : Fˣ := a / image τ a * (b^2 / image τ b)

def charAt (i : Fin 16) (a b : Fˣ) : Fˣ :=
  let c := shifted τ (turns i) a b
  if i.val % 2 = 0 then shortChar τ c.1 c.2 else c.1 / c.2

theorem charAt_zero (a b : Fˣ) : charAt τ 0 a b = shortChar τ a b := rfl

theorem charAt_seven (a b : Fˣ) : charAt τ 7 a b = a/b := rfl

end GI.Wilson
