module

public import GITheory.Algebra.Finite.LinearAction
public import Mathlib.Algebra.Algebra.Opposite

@[expose] public section

/-!
# Right semilinear actions and changes of coordinates

Field and coefficient automorphisms are stored in the pullback direction.
A vector moved by `g` thus changes its scalars by `σ g⁻¹`. A correcting
unit is applied at the source, before moving the vector.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]

structure Semi (σ : G →* K ≃+* K) (V : Type*) [AddCommGroup V] [Module K V] where
  act : G → V →+ V
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g*h) x = act h (act g x)
  act_smul : ∀ g r x, act g (r • x) = σ g⁻¹ r • act g x

namespace Semi

variable {σ : G →* K ≃+* K} (ρ : Semi σ V)

@[simp] theorem cancel (g : G) (x : V) : ρ.act g⁻¹ (ρ.act g x) = x := by
  rw [← ρ.act_mul,mul_inv_cancel,ρ.act_one]

@[simp] theorem reverse (g : G) (x : V) : ρ.act g (ρ.act g⁻¹ x) = x := by
  rw [← ρ.act_mul,inv_mul_cancel,ρ.act_one]

def action : RightAction G V :=
  ⟨fun x g => ρ.act g x,ρ.act_one,fun x g h => ρ.act_mul g h x⟩

def linear {H : Type*} [Group H] (u : H →* G) (hu : ∀ h, σ (u h) = 1) :
    LinearRight K H V where
  act h := {
    __ := ρ.act (u h)
    map_smul' := by
      intro r x
      change ρ.act (u h) (r • x) = r • ρ.act (u h) x
      rw [ρ.act_smul,map_inv,hu,inv_one]
      rfl }
  act_one x := by change ρ.act (u 1) x = x; rw [map_one,ρ.act_one]
  act_mul g h x := by
    change ρ.act (u (g*h)) x = ρ.act (u h) (ρ.act (u g) x)
    rw [map_mul,ρ.act_mul]

def ofLinear (L : LinearRight K G V) : Semi (1 : G →* K ≃+* K) V where
  act g := (L.act g).toAddMonoidHom
  act_one := L.act_one
  act_mul := L.act_mul
  act_smul g r x := map_smul (L.act g) r x

end Semi

structure Coefficients (K G C : Type*) [Field K] [Group G] [Ring C] [Algebra K C] where
  σ : G →* K ≃+* K
  γ : G →* C ≃+* C
  scalar : ∀ g r, γ g (algebraMap K C r) = algebraMap K C (σ g r)
  entrywise : ∀ g, σ g = 1 → γ g = 1

namespace Coefficients

def constant : Coefficients K G C := ⟨1,1,fun _ _ => rfl,fun _ _ => rfl⟩

variable (B : Coefficients K G C)

theorem smul (g : G) (r : K) (x : C) : B.γ g (r • x) = B.σ g r • B.γ g x := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,B.scalar]

def send (g : G) : Cˣ →* Cˣ := Units.map (B.γ g).toMonoidHom

@[simp] theorem send_val (g : G) (u : Cˣ) : (B.send g u).val = B.γ g u.val := rfl

@[simp] theorem send_one (u : Cˣ) : B.send 1 u = u := by
  apply Units.ext
  rw [send_val,map_one]
  rfl

theorem send_mul (g h : G) (u : Cˣ) : B.send (g*h) u = B.send g (B.send h u) := by
  apply Units.ext
  rw [send_val,map_mul,send_val,send_val]
  rfl

def product (g : G) (s t : Cˣ) := s * B.send g t

def inverse (g : G) (s : Cˣ) := B.send g⁻¹ s⁻¹

theorem assoc (g h : G) (s t u : Cˣ) :
    B.product (g*h) (B.product g s t) u = B.product g s (B.product h t u) := by
  rw [product,product,product,product,map_mul,B.send_mul,mul_assoc]

@[simp] theorem undo (g : G) (s : Cˣ) : B.product g s (B.inverse g s) = 1 := by
  rw [product,inverse,← B.send_mul,mul_inv_cancel,B.send_one,mul_inv_cancel]

@[simp] theorem redo (g : G) (s : Cˣ) : B.product g⁻¹ (B.inverse g s) s = 1 := by
  rw [product,inverse,← map_mul,inv_mul_cancel,map_one]

def carry (g : G) (s : Cˣ) (a : C) := B.γ g⁻¹ ((s⁻¹).val * a * s.val)

theorem carry_product (g h : G) (s t : Cˣ) (a : C) :
    B.carry (g*h) (B.product g s t) a = B.carry h t (B.carry g s a) := by
  unfold product carry
  rw [mul_inv_rev,map_mul B.γ,RingAut.mul_apply,Units.val_mul,mul_inv_rev,Units.val_mul,
    ← map_inv (B.send g),send_val,send_val]
  have undo (x : C) : B.γ g⁻¹ (B.γ g x) = x := by
    rw [← RingAut.mul_apply,← map_mul B.γ,inv_mul_cancel,map_one]
    rfl
  simp only [map_mul,undo,mul_assoc]

end Coefficients
end GI.Auxiliary.SingleExponential.Operators
