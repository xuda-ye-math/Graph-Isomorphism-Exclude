module

public import GITheory.LogSquared.Positions.Enumerate
public import GITheory.LogSquared.Positions.Widths
public import GITheory.LogSquared.Positions.Join

@[expose] public section

/-!
# Enumerating the frame witnesses from explicit local alphabets
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Named
variable {G I : Type} [Group G] (A : Named G I)

structure Catalogue where
  vectors : List A.Vectors
  forms : List A.Forms
  listed : ∀ v, v ∈ vectors
  full : ∀ f, f ∈ forms
  vectors_le : vectors.length ≤ Nat.card A.Vectors
  forms_le : forms.length ≤ Nat.card A.Forms

variable {A} (D : A.Catalogue)

def Catalogue.frames (n : ℕ) : List A.Frame := Pairs.scan D.vectors D.forms n

theorem Catalogue.frames_iff (n : ℕ) (x : A.Frame) :
    x ∈ D.frames n ↔ A.length x ≤ n :=
  Pairs.complete _ _ D.listed D.full n x

theorem Catalogue.join [Fintype I] [Finite G] (r m : ℕ) (hm : Nat.card G ≤ 2^m) :
    A.generated m (D.frames (4*r)) = A.core r :=
  A.frame_join r m hm _ (D.frames_iff _)

variable [Fintype I] [∀ i, Finite (A.E i)]
    {r : ℕ} (hw : ∀ i, A.width i ≤ r) (hk : Fintype.card I ≤ 2^r)

include hw hk in
theorem Catalogue.letters :
    D.vectors.length + D.forms.length + 1 ≤ 2^(2*r+2) := by
  let _ : ∀ i, Finite (A.V i) := fun i => Module.finite_of_finite (A.E i)
  let _ : ∀ i, Finite (A.covectors i) := fun i => Module.finite_of_finite (A.E i)
  have h (f : I → ℕ) (hf : ∀ i, f i ≤ 2^A.width i) : ∑ i, f i ≤ 2^(2*r) := by
    refine (Finset.sum_le_sum fun i _ => (hf i).trans
      (Nat.pow_le_pow_right (by decide) (hw i))).trans ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,two_mul,pow_add]
    exact Nat.mul_le_mul_right _ hk
  have hv := D.vectors_le
  have hf := D.forms_le
  rw [Nat.card_sigma] at hv
  rw [Nat.card_sigma] at hf
  have hx := hv.trans (h _ A.vector_size)
  have hy := hf.trans (h _ A.form_size)
  have hp := Nat.pow_pos (n := 2*r) (by decide : 0 < 2)
  rw [pow_add]
  omega

include hw hk in
theorem Catalogue.size (n : ℕ) : (D.frames n).length ≤ 2^((2*r+2)*n) := by
  rw [pow_mul]
  exact (Pairs.count D.vectors D.forms n).trans (Nat.pow_le_pow_left (D.letters hw hk) n)

end Named

end GI.LogSquared.Positions
end

