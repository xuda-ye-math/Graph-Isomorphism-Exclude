module

public import GIReduce.Auxiliary.SingleExponential.Operators.Generators
public import GITheory.Auxiliary.SingleExponential.Operators.Orientation
public import GIReduce.Auxiliary.SingleExponential.Operators.Witness

@[expose] public section

/-!
# Ordered prime-coordinate tests

The same bases serve both for the prescribed labels and for the
smaller recursive request. The exact test uses the ordinary image
of the opposite coefficient algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]

namespace Anchor

variable {n m : ℕ} (b : Basis (Fin n) (ZMod p) V) (c : Basis (Fin m) (ZMod p) C)

abbrev rightBasis := Rectangle.rangeBasis (actionOver (ZMod p) P.post) c b

abbrev bareBasis (b : Basis (Fin n) (ZMod p) V) :=
  standardBasis (rowEndBasis b) (algebraOver (ZMod p) P.bare.E).toSubmodule

variable [Finite V] [Finite C]
variable {H : Subgroup G} (h : H ≤ B.σ.ker) (l : List H) (top : listGroup l = ⊤)

abbrev leftBasis := P.omittedBasis h (c.map (opLinearEquiv (ZMod p))) b l top

variable (x y : V) (hx : P.read x = 1) (hy : P.read y = 1) (g : G)

def direct : P.exactTest.Reply x y g :=
  Question.Reply.exact hx hy (P.bare.reply (Basis.singleton (Fin 1) (ZMod p)) b
    (P.rightBasis b c).2 (P.bareBasis b).2 x hx y g)

variable [H.Normal]

def ask : (P.first h).Reply x y g :=
  (P.probe h).reply (Basis.singleton (Fin 1) (ZMod p)) b
    (P.rightBasis b c).2 (P.leftBasis b c h l top).2 x hx y g

def askFlip : (P.second h).Reply x y g :=
  let _ : Finite Cᵐᵒᵖ := Finite.of_injective unop unop_injective
  (P.flip.ask b (c.map (opLinearEquiv (ZMod p))) h l top x y (congrArg op hx) g).reverse

def projectedReply (rev : Bool) : (P.projected h rev).Reply x y g := by
  cases rev
  · exact P.ask b c h l top x y hx g
  exact P.askFlip b c h l top x y hx g

end Anchor
end GI.Auxiliary.SingleExponential.Operators
