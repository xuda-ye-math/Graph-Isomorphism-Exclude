module

public import GITheory.Group.Suzuki.Action.BruhatParameters

@[expose] public section

/-!
# Explicit matrix forms for the Suzuki Bruhat calculation

The reversed translation is upper triangular. On the other side
one diagonal multiplication gives the same first row.
-/

namespace GI.Suzuki.Bruhat

open Matrix

variable {F : Type*} [Field F] {π : F ≃+* F}

theorem form (π : F ≃+* F) (a b : F) :
    S π a b = !![1,0,0,0; a,1,0,0; b,π a,1,0; N π a b,M π a b,a,1] := rfl

theorem reverse_left (π : F ≃+* F) (a b : F) :
    T F * S π a b = !![N π a b,M π a b,a,1; b,π a,1,0; a,1,0,0; 1,0,0,0] := by
  rw [form]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_four]

theorem reverse_both (π : F ≃+* F) (a b : F) :
    T F * S π a b * T F = !![1,a,M π a b,N π a b; 0,1,π a,b; 0,0,1,a; 0,0,0,1] := by
  rw [reverse_left]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_four]

variable {a b : F} (hπ : ∀ x, π (π x) = x^2) (hn : N π a b ≠ 0)

include hπ hn

theorem left :
    S π (b / N π a b) (a / N π a b) =
      !![1,0,0,0;
         b / N π a b,1,0,0;
         a / N π a b,π b / π (N π a b),1,0;
         (N π a b)⁻¹,M π a b / π (N π a b),b / N π a b,1] := by
  rw [form,map_div₀,leftN hπ hn,leftM hπ hn]

theorem middle {c : Fˣ} (hc : c.val = π (N π a b) / N π a b) :
    D π c * (T F * S π (M π a b / N π a b) (b / π (N π a b))) =
      !![1,a,M π a b,N π a b;
         b / N π a b,π (M π a b) / N π a b,π (N π a b) / N π a b,0;
         M π a b / π (N π a b),N π a b / π (N π a b),0,0;
         (N π a b)⁻¹,0,0,0] := by
  have ht := (map_ne_zero_iff π π.injective).mpr hn
  rw [reverse_left,rightN hπ hn,rightM hπ hn,map_div₀,D,hc,torus_value hπ hn]
  ext i j
  rw [diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [hn] <;> field_simp

end GI.Suzuki.Bruhat
