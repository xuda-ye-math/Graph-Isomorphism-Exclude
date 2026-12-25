module

public import GITheory.Auxiliary.SingleExponential.Operators.Anchor

@[expose] public section

/-!
# Comparison tests and their coefficient algebras

A test retains actual solutions and all singular source intertwiners.
Over one fixed label, any successful unit presents the full fiber by
a single algebra membership test. Conjugacy is required on all
coefficients, so it still detects proper algebras over small fields.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)

namespace Anchor

def centralizer (x : V) : Subalgebra K C where
  carrier := {a | P.right x a = P.left x a}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change P.right x a = P.left x a at ha
    change P.right x b = P.left x b at hb
    change P.right x (a*b) = P.left x (a*b)
    rw [P.right_mul,P.left_mul,ha,← P.commute,hb]
  zero_mem' := by simp [right,left]
  add_mem' {a b} ha hb := by
    change P.right x (a+b) = P.left x (a+b)
    simpa only [right,left,map_add,op_add,unop_add,LinearMap.add_apply] using
      congrArg₂ (· + ·) (show P.right x a = P.left x a from ha)
        (show P.right x b = P.left x b from hb)
  algebraMap_mem' r := by
    change (P.post (algebraMap K C r)).unop x = (P.pre (algebraMap K Cᵐᵒᵖ r)).unop x
    rw [P.post.commutes,P.pre.commutes]

theorem move_right (g : G) (s : Cˣ) (x : V) (a : C) :
    P.move g s (P.right x a) = P.right (P.move g s x) (B.carry g s a) := by
  rw [move,move,Coefficients.carry,← P.act_right,← P.commute,← P.right_mul,← P.right_mul,
    ← mul_assoc,Units.mul_inv_cancel_left]

theorem move_left (g : G) (s : Cˣ) (x : V) (a : C) :
    P.move g s (P.left x a) = P.left (P.move g s x) (B.carry g s a) := by
  rw [move,move,Coefficients.carry,← P.act_left,← P.commute,← P.left_mul,← P.left_mul,
    mul_assoc _ s.val,Units.mul_inv,mul_one]

theorem move_cancel (g : G) (s : Cˣ) (x : V) :
    P.move g⁻¹ (B.inverse g s) (P.move g s x) = x := by
  rw [P.move_mul,B.undo,mul_inv_cancel,P.move_one]

theorem move_injective (g : G) (s : Cˣ) : Function.Injective (P.move g s) :=
  Function.LeftInverse.injective (P.move_cancel g s)

end Anchor

structure Question (P : Anchor B V) where
  test : V → V → G → Cˣ → Prop
  D : V → Subalgebra K C
  retain : ∀ {x y g s}, P.move g s x = y → test x y g s
  singular : ∀ x, P.centralizer x ≤ D x
  at_one : ∀ x s, test x x 1 s ↔ s.val ∈ D x
  times : ∀ {x y z g h s t}, test x y g s → test y z h t →
    test x z (g*h) (B.product g s t)
  inverse : ∀ {x y g s}, test x y g s → test y x g⁻¹ (B.inverse g s)
  normal : ∀ {x y g s}, test x y g s → ∀ a, a ∈ D x ↔ B.carry g s a ∈ D y

def Anchor.exactTest : Question P where
  test x y g s := P.move g s x = y
  D := P.centralizer
  retain := id
  singular _ := le_rfl
  at_one x s := by rw [P.move_iff,inv_one,P.ρ.act_one]; rfl
  times e f := by rw [← P.move_mul,e,f]
  inverse e := by rw [← e,P.move_cancel]
  normal {x y g s} e a := by
    subst y
    change P.right x a = P.left x a ↔ P.right _ _ = P.left _ _
    rw [← P.move_right,← P.move_left,(P.move_injective g s).eq_iff]

namespace Question

variable {P} (Q : Question P) {x y z : V} {g h : G} {s t : Cˣ}

theorem one (x : V) : Q.test x x 1 1 := Q.retain (P.move_one x)

theorem ratio (ht : Q.test x y g t) :
    Q.test x y g s ↔ (s * t⁻¹).val ∈ Q.D x := by
  rw [← Q.at_one]
  constructor
  · intro hs
    have e := Q.times hs (Q.inverse ht)
    rwa [mul_inv_cancel,Coefficients.product,Coefficients.inverse,← B.send_mul,
      mul_inv_cancel,B.send_one] at e
  intro hs
  have e := Q.times hs ht
  rwa [one_mul,Coefficients.product,B.send_one,inv_mul_cancel_right] at e

theorem pullback (h : Q.test x y g s) (a : C) :
    a ∈ Q.D y ↔ s.val * B.γ g a * (s⁻¹).val ∈ Q.D x := by
  have eq : B.carry g s (s.val * B.γ g a * (s⁻¹).val) = a := by
    rw [Coefficients.carry,← mul_assoc (s⁻¹).val _ (s⁻¹).val,
      Units.inv_mul_cancel_left,mul_assoc,Units.inv_mul,mul_one,← RingAut.mul_apply,
      ← map_mul B.γ,inv_mul_cancel,map_one]
    rfl
  rw [Q.normal h,eq]

theorem full_of_full (h : Q.test x y g s) (hx : Q.D x = ⊤) : Q.D y = ⊤ :=
  top_unique fun a _ => (Q.pullback h a).mpr (by rw [hx]; trivial)

theorem proper (h : Q.test x y g s) : Q.D x ≠ ⊤ ↔ Q.D y ≠ ⊤ :=
  not_congr ⟨Q.full_of_full h,Q.full_of_full (Q.inverse h)⟩

end Question
end GI.Auxiliary.SingleExponential.Operators
