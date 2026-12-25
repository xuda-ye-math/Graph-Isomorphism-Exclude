module

public import GITheory.Auxiliary.SingleExponential.Rectangle.Center

@[expose] public section

/-!
# Projective lifts on one side

Centralizing choices over the same permutation label differ by a
central unit. Hence they multiply projectively over the center field
of the coefficient image.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Rectangle

open GI.FiniteAlgebra GI.Position GI.Position.Batches
open GI.Auxiliary.Projection GI.Auxiliary.Residue Module MulOpposite

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {E : Family F G (RowEnd F V)} {g h : G}

namespace Adjusted

def mul (a : Adjusted E g) (b : Adjusted E h) : Adjusted E (g*h) :=
  ⟨a.matrix*b.matrix,E.times a.valid b.valid,
    fun _ hx => (a.central _ hx).mul_left (b.central _ hx)⟩

def one (E : Family F G (RowEnd F V)) [Finite (RowEnd F V)] : Adjusted E 1 :=
  ⟨1,E.identity,fun _ _ => Commute.one_left _⟩

variable [Finite (RowEnd F V)] [IsSimpleRing E.coeff]

def ratio (a b : Adjusted E g) : (Center E.coeff)ˣ :=
  centralScalar (a.matrix*b.matrix⁻¹) (E.quotient a.valid b.valid).1
    (fun _ hx => (a.central _ hx).mul_left (b.central _ hx).units_inv_left)

theorem ratio_apply (a b : Adjusted E g) (x : V) :
    (ratio a b).val • push x b.matrix = push x a.matrix := by
  change push (push x b.matrix) (a.matrix*b.matrix⁻¹) = _
  have h : Commute b.matrix.val (a.matrix*b.matrix⁻¹).val :=
    b.central _ (E.quotient a.valid b.valid).1
  rw [swap h.eq,push_mul,inv_push]

end Adjusted

structure Adjustment (E : Family F G (RowEnd F V)) where
  lift : ∀ g, Adjusted E g
  one : (lift 1).matrix = 1

namespace Adjustment

variable [Finite (RowEnd F V)] [IsSimpleRing E.coeff] (r : Adjustment E)

def action : ProjectiveRight (Center E.coeff) G V where
  act g := over (r.lift g).matrix (r.lift g).central
  act_mul g h := ⟨(r.lift (g*h)).ratio ((r.lift g).mul (r.lift h)),
    fun x => (Adjusted.ratio_apply _ _ x).symm⟩

theorem identity (x : V) : r.action.act 1 x = x := by
  change push x (r.lift 1).matrix = x
  rw [r.one,push_one]

variable (z : Model.Signed r.action)

def scalar (g : G) : (Center E.coeff)ˣ := Classical.choose (z.valid g)

def result (g : G) : Adjusted E g where
  matrix := (r.lift g).matrix * centerUnit (r.scalar z g)
  valid := (E.right ((E.one_iff _).mpr (centerUnit_mem _))).mpr (r.lift g).valid
  central := fun _ ha => ((r.lift g).central _ ha).mul_left (centerUnit_comm _ _ ha)

theorem evaluate (g : G) (x : V) :
    push x (r.result z g).matrix = push x (z.matrix g) :=
  (Classical.choose_spec (z.valid g) x).symm

theorem result_one : (r.result z 1).matrix = 1 := by
  apply Units.ext
  refine row_ext fun x => ?_
  change push x (r.result z 1).matrix = x
  rw [r.evaluate,z.one,push_one]

theorem result_sign (g h : G) :
    (r.result z (g*h)).matrix = (r.result z g).matrix * (r.result z h).matrix ∨
      (r.result z (g*h)).matrix = -((r.result z g).matrix * (r.result z h).matrix) := by
  rcases z.sign g h with e|e
  · left
    apply Units.ext
    refine row_ext fun x => ?_
    change push x (r.result z (g*h)).matrix =
      push (push x (r.result z g).matrix) (r.result z h).matrix
    rw [r.evaluate,r.evaluate,r.evaluate,e,push_mul]
  right
  apply Units.ext
  refine row_ext fun x => ?_
  rw [Units.val_neg,unop_neg,LinearMap.neg_apply]
  change push x (r.result z (g*h)).matrix =
    -push (push x (r.result z g).matrix) (r.result z h).matrix
  rw [r.evaluate,r.evaluate,r.evaluate,e,push,Units.val_neg,unop_neg,LinearMap.neg_apply]
  rfl

end Adjustment

end GI.Auxiliary.SingleExponential.Rectangle
