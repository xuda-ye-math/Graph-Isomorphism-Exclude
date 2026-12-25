module

public import GITheory.Group.Height.Outer.Geck.Lift.Scalar
public import GITheory.Group.Height.Outer.Geck.Weights.Basic

@[expose] public section

/-!
# Compatible coefficient matrices

Compatibility is required in both directions. This makes it stable
under inverses without a choice of determinant formula. Equality over
the source field implies equality after specialization.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}

namespace Specialization

def Compatible (s : Specialization K k) (g : Rep b K) (h : Rep b k) : Prop :=
  ∀ {x y}, (∀ i : Index b, s.rel (x i) (y i)) → ∀ i, s.rel (g x i) (h y i)

structure Paired (s : Specialization K k) (g : Rep b K) (h : Rep b k) : Prop where
  forward : s.Compatible g h
  backward : s.Compatible g⁻¹ h⁻¹

variable {g u : Rep b K} {h v : Rep b k}

theorem Compatible.mul (hg : s.Compatible g h) (hu : s.Compatible u v) :
    s.Compatible (g*u) (h*v) := fun h => hg (hu h)

theorem Paired.mul (hg : s.Paired g h) (hu : s.Paired u v) :
    s.Paired (g*u) (h*v) :=
  ⟨Compatible.mul hg.forward hu.forward,by rw [mul_inv_rev,mul_inv_rev]; exact Compatible.mul hu.backward hg.backward⟩

theorem Paired.inv (hg : s.Paired g h) : s.Paired g⁻¹ h⁻¹ :=
  ⟨hg.backward,by rw [inv_inv,inv_inv]; exact hg.forward⟩

theorem paired_one (s : Specialization K k) : s.Paired (1 : Rep b K) 1 :=
  ⟨fun h => h,by rw [inv_one,inv_one]; exact fun h => h⟩

variable [Fintype ι]

theorem Paired.entry (hg : s.Paired g h) (i j : Index b) :
    s.rel (matrix g i j) (matrix h i j) := by
  rw [matrix_apply,matrix_apply]
  apply hg.forward
  intro l
  by_cases he : l = j
  · rw [he,Pi.single_eq_same,Pi.single_eq_same]; exact s.one
  rw [Pi.single_eq_of_ne he,Pi.single_eq_of_ne he]
  exact s.zero

theorem Paired.delta (hg : s.Paired g h) (i j : Index b) :
    s.rel ((matrix g - 1) i j) ((matrix h - 1) i j) := by
  rw [Matrix.sub_apply,Matrix.sub_apply,sub_eq_add_neg,sub_eq_add_neg]
  apply s.add (hg.entry i j)
  apply s.neg
  simpa only [matrix_one] using (s.paired_one (b := b)).entry i j

theorem Paired.unique (hg : s.Paired g h) (hv : s.Paired g v) : h = v := by
  apply matrix_injective
  ext i j
  exact s.single (hg.entry i j) (hv.entry i j)

theorem Paired.eq_one (hg : s.Paired g h) (he : g = 1) : h = 1 := by
  subst g
  exact hg.unique s.paired_one

end Specialization
end GI.Geck.Bruhat
