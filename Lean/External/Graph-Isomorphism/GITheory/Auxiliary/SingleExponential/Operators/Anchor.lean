module

public import GITheory.Auxiliary.SingleExponential.Operators.Semilinear
public import GITheory.Position.Batches.Coefficients

@[expose] public section

/-!
# Identity coordinates for two commuting actions

The two coefficient actions need only be given on the vector space.
Evaluation at a distinguished coordinate converts the two-unit equation
to a single conjugation equation, including for moving scalars.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]

structure Anchor (B : Coefficients K G C) (V : Type*) [AddCommGroup V] [Module K V] where
  ρ : Semi B.σ V
  post : C →ₐ[K] RowEnd K V
  pre : Cᵐᵒᵖ →ₐ[K] RowEnd K V
  cross : ∀ a b, post a * pre b = pre b * post a
  move_post : ∀ g a x, ρ.act g ((post a).unop x) = (post (B.γ g⁻¹ a)).unop (ρ.act g x)
  move_pre : ∀ g b x, ρ.act g ((pre (op b)).unop x) =
    (pre (op (B.γ g⁻¹ b))).unop (ρ.act g x)
  read : V →ₗ[K] C
  read_post : ∀ a x, read ((post a).unop x) = read x * a
  read_pre : ∀ b x, read ((pre (op b)).unop x) = b * read x
  read_act : ∀ g x, read (ρ.act g x) = B.γ g⁻¹ (read x)

namespace Anchor

variable {B : Coefficients K G C} (P : Anchor B V)

def right (x : V) (a : C) := (P.post a).unop x
def left (x : V) (a : C) := (P.pre (op a)).unop x

@[simp] theorem right_one (x : V) : P.right x 1 = x := by rw [right,map_one,row_one]

@[simp] theorem left_one (x : V) : P.left x 1 = x := by rw [left,op_one,map_one,row_one]

theorem right_mul (x : V) (a b : C) : P.right x (a*b) = P.right (P.right x a) b := by
  rw [right,map_mul,row_mul]
  rfl

theorem left_mul (x : V) (a b : C) : P.left x (a*b) = P.left (P.left x b) a := by
  rw [left,op_mul,map_mul,row_mul]
  rfl

theorem commute (x : V) (a b : C) : P.left (P.right x a) b = P.right (P.left x b) a :=
  congrArg (fun f : RowEnd K V => f.unop x) (P.cross a (op b))

theorem act_right (g : G) (x : V) (a : C) :
    P.ρ.act g (P.right x a) = P.right (P.ρ.act g x) (B.γ g⁻¹ a) :=
  P.move_post g a x

theorem act_left (g : G) (x : V) (a : C) :
    P.ρ.act g (P.left x a) = P.left (P.ρ.act g x) (B.γ g⁻¹ a) :=
  P.move_pre g a x

@[simp] theorem read_right (x : V) (a : C) : P.read (P.right x a) = P.read x * a :=
  P.read_post a x

@[simp] theorem read_left (x : V) (a : C) : P.read (P.left x a) = a * P.read x :=
  P.read_pre a x

def byRight (g : G) (s : Cˣ) (x : V) := P.ρ.act g (P.right x s.val)
def move (g : G) (s : Cˣ) (x : V) := P.ρ.act g (P.left (P.right x s.val) (s⁻¹).val)

theorem forced {x y : V} (hx : P.read x = 1) (hy : P.read y = 1) {g : G} {a b : Cˣ}
    (h : P.ρ.act g (P.left (P.right x a.val) b.val) = y) : b = a⁻¹ := by
  have e := congrArg P.read h
  rw [P.read_act,P.read_left,P.read_right,hx,one_mul,hy,← map_one (B.γ g⁻¹)] at e
  exact eq_inv_of_mul_eq_one_left (Units.ext ((B.γ g⁻¹).injective e))

theorem two_units {x y : V} (hx : P.read x = 1) (hy : P.read y = 1) (g : G) :
    (∃ a b : Cˣ, P.ρ.act g (P.left (P.right x a.val) b.val) = y) ↔ ∃ s, P.move g s x = y := by
  constructor
  · rintro ⟨a,b,h⟩
    obtain rfl := P.forced hx hy h
    exact ⟨a,h⟩
  rintro ⟨s,h⟩
  exact ⟨s,s⁻¹,h⟩

theorem move_iff (g : G) (s : Cˣ) (x y : V) :
    P.move g s x = y ↔ P.right x s.val = P.left (P.ρ.act g⁻¹ y) s.val := by
  constructor
  · rintro rfl
    rw [move,Semi.cancel,← P.left_mul,Units.mul_inv,P.left_one]
  intro h
  rw [move,h,← P.left_mul,Units.inv_mul,P.left_one,Semi.reverse]

@[simp] theorem byRight_one (x : V) : P.byRight 1 1 x = x := by
  rw [byRight,Units.val_one,right_one,P.ρ.act_one]

@[simp] theorem move_one (x : V) : P.move 1 1 x = x := by
  rw [move,inv_one,Units.val_one,right_one,left_one,P.ρ.act_one]

theorem byRight_mul (g h : G) (s t : Cˣ) (x : V) :
    P.byRight h t (P.byRight g s x) = P.byRight (g*h) (B.product g s t) x := by
  rw [byRight,byRight,byRight,Coefficients.product,Units.val_mul,B.send_val,
    P.right_mul,P.ρ.act_mul,P.act_right g (P.right x s.val),← RingAut.mul_apply,
    ← map_mul B.γ,inv_mul_cancel,map_one]
  rfl

theorem move_mul (g h : G) (s t : Cˣ) (x : V) :
    P.move h t (P.move g s x) = P.move (g*h) (B.product g s t) x := by
  rw [move,move,move,Coefficients.product,Units.val_mul,mul_inv_rev,Units.val_mul,
    ← map_inv (B.send g),B.send_val,B.send_val,P.right_mul,P.left_mul,
    P.commute (P.right x s.val) _ (s⁻¹).val,P.ρ.act_mul,P.act_left g _ (B.γ g (t⁻¹).val),
    P.act_right g (P.left _ _)]
  have undo (a : C) : B.γ g⁻¹ (B.γ g a) = a := by
    rw [← RingAut.mul_apply,← map_mul B.γ,inv_mul_cancel,map_one]
    rfl
  rw [undo,undo]

end Anchor
end GI.Auxiliary.SingleExponential.Operators
