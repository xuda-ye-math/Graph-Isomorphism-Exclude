module

public import GITheory.Group.Suzuki.Action.BruhatMatrices

@[expose] public section

/-!
# The Suzuki big cell

Every nonidentity upper translation is a product of a lower
translation, a diagonal element, the reversal and a second lower
translation. The norm proof also works in the two-element field.
-/

namespace GI.Suzuki

open Matrix Bruhat

variable {F : Type*} [Field F] {π : F ≃+* F}

set_option maxHeartbeats 800000 in
theorem bruhat_explicit (hπ : ∀ x, π (π x) = x^2) {a b : F} (hn : N π a b ≠ 0)
    {c : Fˣ} (hc : c.val = π (N π a b) / N π a b) :
    T F * S π a b * T F =
      S π (b / N π a b) (a / N π a b) * D π c * T F *
        S π (M π a b / N π a b) (b / π (N π a b)) := by
  let _ : CharP F 2 := charP hπ
  have ht := (map_ne_zero_iff π π.injective).mpr hn
  rw [reverse_both,mul_assoc,mul_assoc,middle hπ hn hc,Bruhat.left hπ hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_four,hn] <;>
    field_simp <;> simp only [N,M,map_add,map_mul,map_pow,hπ] <;> ring_nf <;> reduce_mod_char!

theorem bruhat (hπ : ∀ x, π (π x) = x^2) (a b : F) (h : ¬ (a = 0 ∧ b = 0)) :
    ∃ (x y r s : F) (c : Fˣ), T F * S π a b * T F = S π x y * D π c * T F * S π r s := by
  have hn := Bruhat.nonzero hπ h
  let c := Units.mk0 (π (N π a b) / N π a b)
    (div_ne_zero ((map_ne_zero_iff π π.injective).mpr hn) hn)
  exact ⟨_,_,_,_,c,bruhat_explicit hπ hn rfl⟩

end GI.Suzuki
