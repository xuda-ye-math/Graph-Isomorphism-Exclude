module

public import GITheory.Algebra.Finite.LinearAction

@[expose] public section

/-!
# Separating linear projections with transported kernels

The action between coordinate spaces is determined by the action
on the original space. The computation may use any right inverse
of the source projection. Surjectivity proves independence of the
choice and the exact composition law.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra Module

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]

structure Family (ρ : LinearRight F G V) where
  I : Type
  [finite : Fintype I]
  labels : RightAction G I
  W : I → Type
  [add : ∀ i, AddCommGroup (W i)]
  [module : ∀ i, Module F (W i)]
  q : ∀ i, V →ₗ[F] W i
  onto : ∀ i, Function.Surjective (q i)
  joint : Function.Injective (fun v i => q i v)
  carry : ∀ i g v, q i v = 0 → q (labels.act i g) (ρ.act g v) = 0

attribute [instance] Family.finite Family.add Family.module

namespace Family

variable {ρ : LinearRight F G V} (A : Family ρ)
    {i j k : A.I} {g h : G}

theorem equal (hg : A.labels.act i g = j) {x y : V} (he : A.q i x = A.q i y) :
    A.q j (ρ.act g x) = A.q j (ρ.act g y) := by
  have h := A.carry i g (x-y) (by rw [map_sub,sub_eq_zero,he])
  rwa [hg,map_sub,map_sub,sub_eq_zero] at h

def lift (i : A.I) : A.W i →ₗ[F] V :=
  Classical.choose ((A.q i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (A.onto i)))

theorem lift_eq (i : A.I) (w : A.W i) : A.q i (A.lift i w) = w :=
  LinearMap.congr_fun (Classical.choose_spec ((A.q i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (A.onto i)))) w

def transfer (g : G) (_ : A.labels.act i g = j) : A.W i →ₗ[F] A.W j :=
  (A.q j).comp ((ρ.act g).comp (A.lift i))

theorem transfer_eq (hg : A.labels.act i g = j) (x : V) :
    A.transfer g hg (A.q i x) = A.q j (ρ.act g x) :=
  A.equal hg (A.lift_eq i _)

theorem unique (hg : A.labels.act i g = j) (f : A.W i →ₗ[F] A.W j)
    (hf : ∀ x, f (A.q i x) = A.q j (ρ.act g x)) : f = A.transfer g hg := by
  apply LinearMap.ext
  intro w
  obtain ⟨x,rfl⟩ := A.onto i w
  exact (hf x).trans (A.transfer_eq hg x).symm

theorem transfer_one (w : A.W i) :
    A.transfer 1 (A.labels.act_one i) w = w := by
  obtain ⟨x,rfl⟩ := A.onto i w
  rw [A.transfer_eq,ρ.act_one]

theorem transfer_mul (hg : A.labels.act i g = j) (hh : A.labels.act j h = k)
    (hu : A.labels.act i (g*h) = k) (w : A.W i) :
    A.transfer (g*h) hu w = A.transfer h hh (A.transfer g hg w) := by
  obtain ⟨x,rfl⟩ := A.onto i w
  rw [A.transfer_eq,A.transfer_eq,A.transfer_eq,ρ.act_mul]

def transport (g : G) (hg : A.labels.act i g = j) : A.W i ≃ₗ[F] A.W j where
  toLinearMap := A.transfer g hg
  invFun := A.transfer g⁻¹ ((A.labels.act_eq_iff _ _ _).mp hg)
  left_inv w := by
    change A.transfer _ ((A.labels.act_eq_iff _ _ _).mp hg) (A.transfer g hg w) = w
    obtain ⟨x,rfl⟩ := A.onto i w
    rw [A.transfer_eq,A.transfer_eq,← ρ.act_mul,mul_inv_cancel,ρ.act_one]
  right_inv w := by
    change A.transfer g hg (A.transfer _ ((A.labels.act_eq_iff _ _ _).mp hg) w) = w
    obtain ⟨x,rfl⟩ := A.onto j w
    rw [A.transfer_eq,A.transfer_eq,← ρ.act_mul,inv_mul_cancel,ρ.act_one]

def fixed (i : A.I) : LinearRight F (A.labels.stabilizer i) (A.W i) where
  act g := A.transfer g.val g.property
  act_one := A.transfer_one
  act_mul g h := A.transfer_mul g.property h.property (g*h).property

theorem fixed_eq (g : A.labels.stabilizer i) (x : V) :
    (A.fixed i).act g (A.q i x) = A.q i (ρ.act g.val x) :=
  A.transfer_eq g.property x

theorem dimension [Module.Finite F V] (i : A.I) : finrank F (A.W i) ≤ finrank F V :=
  LinearMap.finrank_le_finrank_of_surjective (A.onto i)

end Family
end GI.Vector.Coordinates
