module

public import GIMachine.Quartic.Field.Basic

@[expose] public section

/-!
# Inversion without an exponentiation primitive

Scan the residue interval for a multiplicative inverse. At zero the
machine returns zero as required by the field operations.
-/

namespace GI.RAM.Quartic.Coeff

open Formula

theorem locate_inv {q : ℕ} [hq : Fact q.Prime] (x : ZMod q) :
    (if x.val = 0 then 0 else First.Parent.locate q
      (fun j => (x * (j : ZMod q)).val) 1) = (x⁻¹).val := by
  by_cases hx : x = 0
  · rw [ite_eq_left ((ZMod.val_eq_zero _).mpr hx), hx, inv_zero, ZMod.val_zero]
  rw [ite_eq_right ((ZMod.val_ne_zero _).mpr hx)]
  apply First.Parent.locate_first ⟨(x⁻¹).val, ZMod.val_lt _⟩
  · change (x * ((x⁻¹).val : ZMod q)).val = 1
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hx]
    exact (ZMod.val_eq_one hq.out.one_lt _).mpr rfl
  · intro j hj he
    change j < (x⁻¹).val at hj
    have h : x * (j : ZMod q) = 1 := (ZMod.val_eq_one hq.out.one_lt _).mp he
    have eq : (j : ZMod q) = x⁻¹ := mul_left_cancel₀ hx (h.trans (mul_inv_cancel₀ hx).symm)
    have ht : j < q := hj.trans (ZMod.val_lt _)
    exact hj.ne ((ZMod.val_natCast_of_lt ht).symm.trans (congrArg ZMod.val eq))

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {x y : ∀ a, ZMod (p a)}

theorem inv (hx : Coeff Γ x) (hp : Num Γ p) : Coeff Γ (fun a => (x a)⁻¹) := by
  have candidate := hx.lift.mul (cast (Num.index Γ) hp.lift) hp.lift
  have hit := First.Atom.Prime.locate hp candidate.num (Num.const Γ 1)
  exact (hx.num.iteEq (Num.const Γ 0) (Num.const Γ 0) hit).congr fun a => locate_inv (x a)

theorem div (hx : Coeff Γ x) (hy : Coeff Γ y) (hp : Num Γ p) :
    Coeff Γ (fun a => x a / y a) :=
  (hx.mul (hy.inv hp) hp).congr fun _ => (div_eq_mul_inv ..).symm

end GI.RAM.Quartic.Coeff
