module

public import GITheory.Auxiliary.SingleExponential.Projection.Change

@[expose] public section

/-!
# Canonical matrices for arbitrary projective words

Normalize a nonzero vector by its first nonzero coordinate. Applied to
the image of one basis vector, this chooses a matrix on the projective
line and leaves the identity matrix fixed. The pivot only scans the
native coordinates of that vector.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Module GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V G : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G]
    {n : ℕ} (b : Basis (Fin n) F V) (v : V) (hv : v ≠ 0)

def pivot : Fin n :=
  (b.repr v).support.min' (Finsupp.support_nonempty_iff.mpr
    ((map_ne_zero_iff b.repr b.repr.injective).mpr hv))

theorem nonzero : b.repr v (pivot b v hv) ≠ 0 :=
  Finsupp.mem_support_iff.mp (Finset.min'_mem _ _)

theorem first {j : Fin n} (hj : j < pivot b v hv) : b.repr v j = 0 := by
  by_contra he
  exact hj.not_ge (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr he))

def lead : Fˣ := Units.mk0 _ (nonzero b v hv)

theorem scaled (w : V) (hw : w ≠ 0) (c : Fˣ) (e : v = (c : F) • w) :
    lead b v hv = c * lead b w hw := by
  have h (j : Fin n) : b.repr v j = c.val * b.repr w j := by
    rw [e,map_smul,Finsupp.smul_apply,smul_eq_mul]
  have hm : pivot b v hv = pivot b w hw := by
    apply le_antisymm
    · by_contra! hl
      have he := first b v hv hl
      rw [h] at he
      exact mul_ne_zero c.ne_zero (nonzero b w hw) he
    by_contra! hl
    apply nonzero b v hv
    rw [h,first b w hw hl,mul_zero]
  apply Units.ext
  change b.repr v _ = c.val * b.repr w _
  rw [hm,h]

theorem basis_lead (i : Fin n) : lead b (b i) (b.ne_zero i) = 1 := by
  have hp := nonzero b (b i) (b.ne_zero i)
  apply Units.ext
  change b.repr (b i) _ = (1 : F)
  rw [Basis.repr_self,Finsupp.single_apply] at hp ⊢
  split
  · rfl
  · rename_i he
    exact (hp (ite_eq_right he)).elim

variable (i : Fin n) (a : (RowEnd F V)ˣ)

theorem moving : push (b i) a ≠ 0 :=
  (map_ne_zero_iff (asEquiv a) (asEquiv a).injective).mpr (b.ne_zero i)

def multiplier := lead b (push (b i) a) (moving b i a)

def canon := Model.scale (multiplier b i a)⁻¹ a

theorem apply_scale (c : Fˣ) (x : V) :
    push x (Model.scale c a) = (c : F) • push x a := by
  change ((algebraMap F (RowEnd F V) c.val * a.val).unop x) = _
  rw [row_mul,Algebra.algebraMap_eq_smul_one]
  exact map_smul a.val.unop c.val x

theorem apply_canon (x : V) :
    push x (canon b i a) = (↑(multiplier b i a)⁻¹ : F) • push x a := apply_scale _ _ _

theorem canon_one : canon b i 1 = 1 := by
  have he : multiplier b i 1 = 1 := basis_lead b i
  rw [canon,he,inv_one,Model.scale,map_one,one_mul]

variable (ρ : ProjectiveRight F G V) (one : ∀ x, ρ.act 1 x = x)

def choice (one : ∀ x, ρ.act 1 x = x) : Model.Choice ρ where
  matrix g := canon b i (rowUnit (ρ.act g))
  one := by
    rw [show rowUnit (ρ.act 1) = 1 from Units.ext (row_ext one),canon_one]
  valid g := ⟨_,apply_canon b i (rowUnit (ρ.act g))⟩

theorem canonical (g : G) (h : Model.Matches ρ g a) :
    canon b i a = (choice b i ρ one).matrix g := by
  obtain ⟨c,hc⟩ := h
  let t := rowUnit (ρ.act g)
  have he : multiplier b i a = c * multiplier b i t :=
    scaled b _ (moving b i a) _ (moving b i t) c (hc _)
  apply Units.ext
  refine row_ext fun x => ?_
  change push x (canon b i a) = push x (canon b i t)
  rw [apply_canon,apply_canon,hc,he,mul_inv_rev,← mul_smul,← Units.val_mul,inv_mul_cancel_right]
  rfl

end GI.Auxiliary.SingleExponential.Central
