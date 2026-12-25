module

public import GITheory.LogSquared.Polar.Middle
public import GITheory.LogSquared.Dense.Block
public import GITheory.Group.Classical.Block

@[expose] public section

/-!
# Twisted transpose and additive parameters for both radicals
-/

set_option autoImplicit false
namespace GI.LogSquared.Polar
open Matrix GI.LogSquared.Dense
open scoped MatrixGroups
variable {F : Type} [Field F] {k l m : ℕ} (σ : F ≃+* F) (δ : F)

def adj (X : Rect F k l) : Rect F l k := Xᵀ.map σ

theorem adj_mul (X : Rect F k l) (Y : Rect F l m) :
    adj σ (X*Y) = adj σ Y * adj σ X := by
  rw [adj,transpose_mul,Matrix.map_mul]
  rfl

theorem adj_one : adj σ (1 : Square F k) = 1 := by
  rw [adj,transpose_one,Matrix.map_one σ (map_zero σ) (map_one σ)]

theorem adj_add (X Y : Rect F k l) : adj σ (X+Y) = adj σ X + adj σ Y := by
  ext i j
  exact map_add σ (X j i) (Y j i)

theorem adj_sub (X Y : Rect F k l) : adj σ (X-Y) = adj σ X - adj σ Y := by
  ext i j
  exact map_sub σ (X j i) (Y j i)

theorem adj_twice (hs : Function.Involutive σ) (X : Rect F k l) :
    adj σ (adj σ X) = X := by
  ext i j
  exact hs (X i j)

theorem adj_elementary (p i : Fin k) (s : F) :
    adj σ (transvection p i s) = transvection i p (σ s) := by
  rw [transvection,adj_add,adj_one,adj,transpose_single,Matrix.map_single,transvection]

def fold : Square F k →+ Square F k where
  toFun X := X + δ • adj σ X
  map_zero' := by simp [adj,Matrix.map_zero σ (map_zero σ)]
  map_add' := by
    intro X Y
    rw [adj_add,smul_add]
    abel

theorem fold_inj : Function.Injective (fun x : Triangle F k => fold σ δ (strict x)) := by
  intro x y h
  funext ⟨j,i⟩
  let a : Fin k := ⟨i.val,i.isLt.trans j.isLt⟩
  have ha : a < j := i.isLt
  have he : strict x a j + δ * σ (strict x j a) = strict y a j + δ * σ (strict y j a) :=
    congrArg (fun X : Square F k => X a j) h
  rw [strict_zero x ha.le,strict_zero y ha.le,map_zero,mul_zero,add_zero,add_zero] at he
  rwa [← strict_read x j i,← strict_read y j i]

theorem fold_congr (hs : Function.Involutive σ) (P : Rect F l k) (X : Square F k) :
    fold σ δ (P*X*adj σ P) = P*fold σ δ X*adj σ P := by
  change _ + δ • adj σ _ = P*(X + δ • adj σ X)*adj σ P
  rw [adj_mul,adj_mul,adj_twice σ hs,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc P (adj σ X)]

end GI.LogSquared.Polar
