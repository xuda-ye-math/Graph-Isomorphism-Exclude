module

public import GITheory.Auxiliary.Radical.Diagonal.Product

@[expose] public section

/-!
# Two commuting actions on a layer

The same carrier can be used with several different coefficient
algebras. Keep the two representations explicit.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra

variable {F C D V : Type*} [Field F] [Ring C] [Ring D] [Algebra F C] [Algebra F D]
    [AddCommGroup V] [Module F V]

structure Actions (F C D V : Type*) [Field F] [Ring C] [Ring D] [Algebra F C] [Algebra F D]
    [AddCommGroup V] [Module F V] where
  left : C →ₐ[F] End F V
  right : Dᵐᵒᵖ →ₐ[F] End F V
  commute : ∀ c d x, left c (right (op d) x) = right (op d) (left c x)

namespace Actions

variable (A : Actions F C D V)

def post (d : D) := A.right (op d)

theorem left_mul (c e : C) (x : V) : A.left (c*e) x = A.left c (A.left e x) := by
  rw [map_mul]
  rfl

theorem post_mul (d e : D) (x : V) : A.post (d*e) x = A.post e (A.post d x) := by
  rw [post,op_mul,map_mul]
  rfl

@[simp] theorem left_one (x : V) : A.left 1 x = x := by rw [map_one]; rfl
@[simp] theorem post_one (x : V) : A.post 1 x = x := by rw [post,op_one,map_one]; rfl

theorem mixed (c : C) (d : D) (x : V) :
    A.left c (A.post d x) = A.post d (A.left c x) := A.commute _ _ _

def restrict {R S : Type*} [Ring R] [Ring S] [Algebra F R] [Algebra F S]
    (c : R →ₐ[F] C) (d : S →ₐ[F] D) : Actions F R S V where
  left := A.left.comp c
  right := A.right.comp d.op
  commute _ _ _ := A.commute _ _ _

end Actions

namespace Actions

variable (A : Actions F C C V)

def central (v : V) := ∀ c, A.left c v = A.post c v

def bracket (v : V) : C →ₗ[F] V where
  toFun c := A.left c v - A.post c v
  map_add' c d := by
    simp only [post,map_add,op_add,LinearMap.add_apply]
    abel
  map_smul' t c := by
    simp only [post,map_smul,op_smul,LinearMap.smul_apply,smul_sub,RingHom.id_apply]

def rule (δ : C →+ V) := ∀ a b, δ (a*b) = A.left a (δ b) + A.post b (δ a)

end Actions

end GI.Auxiliary.Radical
