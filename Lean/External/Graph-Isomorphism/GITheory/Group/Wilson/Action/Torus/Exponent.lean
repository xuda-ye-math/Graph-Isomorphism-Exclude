module

public import GITheory.Group.Wilson.Action.Torus.Basic
public import GITheory.Group.Wilson.Action.Characters

@[expose] public section

/-!
# Twisted exponents of torus characters

Represent the map sending a unit to its r-th power times the s-th
power of its twist by the pair of integers (r,s). Composition uses
the relation that applying the twist twice squares the unit.
-/

namespace GI.Wilson.Exponent

abbrev Power := ℤ × ℤ
abbrev Row := Power × Power

def prod (p q : Power) : Power :=
  (p.1*q.1 + 2*p.2*q.2, p.2*q.1 + p.1*q.2)

theorem prod_comm (p q : Power) : prod p q = prod q p := by
  unfold prod
  congr 1 <;> ring

variable {F : Type*} [Field F] (τ : F ≃+* F)

def act (p : Power) (a : Fˣ) : Fˣ := a^p.1 * image τ a ^ p.2

theorem act_one (p : Power) : act τ p 1 = 1 := by
  simp [act,image_one]

theorem act_twist (a : Fˣ) : act τ (0,1) a = image τ a := by
  simp [act]

theorem act_mul (p : Power) (a b : Fˣ) :
    act τ p (a*b) = act τ p a * act τ p b := by
  simp only [act,image_mul,mul_zpow]
  ac_rfl

theorem act_div (p : Power) (a b : Fˣ) :
    act τ p (a/b) = act τ p a / act τ p b := by
  simp only [act,image_div,div_zpow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem act_add (p q : Power) (a : Fˣ) :
    act τ (p+q) a = act τ p a * act τ q a := by
  simp only [act,Prod.fst_add,Prod.snd_add,zpow_add]
  ac_rfl

theorem act_sub (p q : Power) (a : Fˣ) :
    act τ (p-q) a = act τ p a / act τ q a := by
  simp only [act,Prod.fst_sub,Prod.snd_sub,zpow_sub,div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem act_neg (p : Power) (a : Fˣ) :
    act τ (-p) a = (act τ p a)⁻¹ := by
  simp only [act,Prod.fst_neg,Prod.snd_neg,zpow_neg,mul_inv_rev]
  ac_rfl

theorem image_zpow (a : Fˣ) (n : ℤ) : image τ (a^n) = image τ a ^ n :=
  map_zpow (Units.map τ.toRingHom.toMonoidHom) a n

variable {τ}

theorem act_prod (hτ : Twist τ) (p q : Power) (a : Fˣ) :
    act τ q (act τ p a) = act τ (prod p q) a := by
  have h : image τ (image τ a) = a ^ (2 : ℤ) := by rw [image_image hτ,zpow_ofNat]
  simp only [act,prod,image_mul,image_zpow,h,mul_zpow,← zpow_mul,zpow_add]
  ac_rfl

def rotate : ℕ → Row → Row
  | 0, w => w
  | n+1, w =>
    let z := rotate n w
    (prod (0,1) z.1 + z.2, -z.1)

def value (τ : F ≃+* F) (w : Row) (a b : Fˣ) : Fˣ := act τ w.1 a * act τ w.2 b

theorem value_rotate (hτ : Twist τ) (w : Row) (n : ℕ) (a b : Fˣ) :
    value τ w (shifted τ n a b).1 (shifted τ n a b).2 =
      value τ (rotate n w) a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [shifted,ih,rotate]
    simp only [value,act_add,act_neg,← act_prod hτ,act_twist,act_div]
    rw [div_eq_mul_inv]
    ac_rfl

def row (i : Fin 16) : Row :=
  rotate (turns i) (if i.val % 2 = 0 then ((1,-1),(2,-1)) else ((1,0),(-1,0)))

theorem charAt_eq (hτ : Twist τ) (i : Fin 16) (a b : Fˣ) :
    charAt τ i a b = value τ (row i) a b := by
  rw [row,← value_rotate hτ]
  by_cases hi : i.val % 2 = 0 <;> simp [charAt,hi,value,act,shortChar,div_eq_mul_inv]

end GI.Wilson.Exponent
