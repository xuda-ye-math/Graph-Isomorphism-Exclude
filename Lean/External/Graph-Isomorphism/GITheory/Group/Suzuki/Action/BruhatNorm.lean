module

public import GITheory.Group.Suzuki.Action.Binary
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-!
# Nonvanishing of the Suzuki norm

The lower left entry of the translation is a times its adjacent
entry plus the twist of b. Its twist is a linear combination of
the original two entries. These identities rule out an isotropic
nonzero parameter pair.
-/

namespace GI.Suzuki.Bruhat

variable {F : Type*} [Field F] {π : F ≃+* F}

def M (π : F ≃+* F) (a b : F) := a * π a + b

def N (π : F ≃+* F) (a b : F) := a^2 * π a + a*b + π b

theorem norm_eq (π : F ≃+* F) (a b : F) : N π a b = a * M π a b + π b := by
  unfold N M
  ring

theorem twistM (hπ : ∀ x, π (π x) = x^2) (a b : F) :
    π (M π a b) = a^2 * π a + π b := by
  rw [M,map_add,map_mul,hπ,mul_comm]

theorem twistN (hπ : ∀ x, π (π x) = x^2) (a b : F) :
    π (N π a b) = (π a)^2 * a^2 + π a * π b + b^2 := by
  rw [N,map_add,map_add,map_mul,map_mul,map_pow,hπ,hπ]

theorem twist_eq (hπ : ∀ x, π (π x) = x^2) (a b : F) :
    π (N π a b) = π a * N π a b + b * M π a b := by
  let _ : CharP F 2 := charP hπ
  rw [twistN hπ]
  unfold N M
  ring_nf
  reduce_mod_char!

theorem nonzero (hπ : ∀ x, π (π x) = x^2) {a b : F} (h : ¬ (a = 0 ∧ b = 0)) :
    N π a b ≠ 0 := by
  intro hn
  have he := twist_eq hπ a b
  rw [hn,map_zero,mul_zero,zero_add] at he
  have hb : b = 0 := by
    rcases mul_eq_zero.mp he.symm with hb|hm
    · exact hb
    rw [norm_eq,hm,mul_zero,zero_add] at hn
    exact (map_eq_zero_iff π π.injective).mp hn
  rw [N,hb,mul_zero,map_zero,add_zero,add_zero] at hn
  refine h ⟨?_,hb⟩
  exact (mul_eq_zero.mp hn).elim sq_eq_zero_iff.mp
    ((map_eq_zero_iff π π.injective).mp)

end GI.Suzuki.Bruhat
