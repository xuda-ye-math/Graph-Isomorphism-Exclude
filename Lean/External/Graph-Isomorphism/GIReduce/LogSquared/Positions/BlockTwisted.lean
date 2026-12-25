module

public import GIReduce.LogSquared.Positions.BlockSections
public import GITheory.Algebra.Finite.LinearAction

@[expose] public section

/-!
# Compatible lifts through a quotient, with a common unit ambiguity
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module GI.FiniteAlgebra
variable {A Z V G k : Type} [Ring A] [Group G] [Field k]
    [AddCommGroup Z] [Module A Z] [Module k Z]
    [AddCommGroup V] [Module A V] [Module k V] {p : Z →ₗ[A] V}

structure Lifts (k G : Type) [Field k] [Group G] [Module k Z] [Module k V]
    (p : Z →ₗ[A] V) where
  high : G → Z ≃ₗ[k] Z
  low : G → V ≃ₗ[k] V
  twist : G → A ≃+* A
  high_smul : ∀ g a z, high g (a • z) = twist g a • high g z
  low_smul : ∀ g a v, low g (a • v) = twist g a • low g v
  square : ∀ g z, p (high g z) = low g (p z)
  unit : ∀ g h, ∃ a : Aˣ, (∀ z, high (g*h) z = (a : A) • high h (high g z)) ∧
    ∀ v, low (g*h) v = (a : A) • low h (low g v)

namespace Lifts

variable (D : Lifts k G p)

def move (g : G) (f : V →ₗ[A] Z) : V →ₗ[A] Z where
  toFun v := D.high g (f ((D.low g).symm v))
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' a v := by
    obtain ⟨b,rfl⟩ := (D.twist g).surjective a
    obtain ⟨w,rfl⟩ := (D.low g).surjective v
    rw [← D.low_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      map_smul, D.high_smul]
    rfl

@[simp] theorem move_low (g : G) (f : V →ₗ[A] Z) (v : V) :
    D.move g f (D.low g v) = D.high g (f v) := by
  change D.high g (f ((D.low g).symm _)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem move_injective (g : G) : Function.Injective (D.move g) := by
  intro f t he
  ext v
  apply (D.high g).injective
  rw [← D.move_low, ← D.move_low, he]

theorem move_mul (g h : G) (f : V →ₗ[A] Z) :
    D.move (g*h) f = D.move h (D.move g f) := by
  obtain ⟨a,hu,hv⟩ := D.unit g h
  ext v
  obtain ⟨w,rfl⟩ := (D.low (g*h)).surjective v
  rw [D.move_low, hu, hv, map_smul, D.move_low, D.move_low]

theorem move_one (f : V →ₗ[A] Z) : D.move 1 f = f := by
  apply D.move_injective 1
  rw [← D.move_mul, one_mul]

end Lifts

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

