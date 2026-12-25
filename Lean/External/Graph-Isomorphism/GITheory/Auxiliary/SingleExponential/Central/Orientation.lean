module

public import GITheory.Auxiliary.SingleExponential.Central.Pivot

@[expose] public section

/-!
# Representatives up to sign in prime coordinates

Choose the sign giving the smaller residue at the first nonzero entry
of one column. In characteristic two both options coincide. The identity
operator is always chosen over its negative.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Module GI.Position.Batches GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {p n : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V) (i : Fin n) (u : (RowEnd F V)ˣ)

theorem push_neg (x : V) : push x (-u) = -push x u := rfl

theorem image_ne : push (b i) u ≠ 0 :=
  (map_ne_zero_iff (asEquiv u) (asEquiv u).injective).mpr (b.ne_zero i)

def residue := (lead b (push (b i) u) (image_ne b i u)).val

theorem residue_ne : residue b i u ≠ 0 := (lead b _ (image_ne b i u)).ne_zero

theorem residue_neg : residue b i (-u) = -residue b i u := by
  have h := scaled b _ (image_ne b i (-u)) _ (image_ne b i u) (-1)
    (by rw [push_neg,Units.val_neg,Units.val_one,neg_one_smul])
  rw [residue,h,Units.val_mul,Units.val_neg,Units.val_one,neg_one_mul]
  rfl

def orient := if (residue b i u).val ≤ (-residue b i u).val then u else -u

theorem orient_cases : orient b i u = u ∨ orient b i u = -u := by
  unfold orient
  split <;> simp

theorem orient_neg : orient b i (-u) = orient b i u := by
  rw [orient,orient,residue_neg,neg_neg,neg_neg]
  split
  · rename_i h
    split
    · rename_i k
      have he := ZMod.val_injective p (k.antisymm h)
      have he' : (1 : ZMod p) = -1 := by
        apply mul_right_cancel₀ (residue_ne b i u)
        rw [one_mul,neg_one_mul]
        exact he
      refine Units.ext (row_ext fun x => ?_)
      change -push x u = push x u
      rw [← neg_one_smul (ZMod p),← he',one_smul]
    · rfl
  · rename_i h
    rw [ite_eq_left (le_of_not_ge h)]

theorem orient_one : orient b i (1 : (RowEnd F V)ˣ) = 1 := by
  have h : residue b i (1 : (RowEnd F V)ˣ) = 1 :=
    congrArg Units.val (basis_lead b i)
  rw [orient,h,ZMod.val_one]
  exact ite_eq_left (ZMod.val_pos.mpr (neg_ne_zero.mpr one_ne_zero))

end GI.Auxiliary.SingleExponential.Central
