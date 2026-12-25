module

public import GITheory.Auxiliary.SingleExponential.Operators.Fixed
public import GITheory.Auxiliary.SingleExponential.Operators.PrimeAction
public import GITheory.Auxiliary.SingleExponential.Operators.Rule

@[expose] public section

/-!
# A constant coefficient anchor as a two-correction problem
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Anchor

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
    (P : Anchor (Coefficients.constant (K := K) (G := G) (C := C)) V)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    [Algebra (ZMod p) C] [IsScalarTower (ZMod p) K C]
    [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]

def genuineSide : Side (ZMod p) G V where
  coeff := (actionOver (ZMod p) P.post).range
  action := P.ρ.prime p
  commute g _ hf := by
    obtain ⟨c,rfl⟩ := hf
    exact row_ext fun x => (P.move_post g c x).symm

def genuinePair : Pair (ZMod p) G V (actionOver (ZMod p) P.post).range
    (actionOver (ZMod p) P.pre).range where
  D := (P.genuineSide p).context
  commutes g x b := by
    rcases b with ⟨_,c,rfl⟩
    exact P.move_pre g c.unop x
  cross a b x := by
    rcases a with ⟨_,c,rfl⟩
    rcases b with ⟨_,d,rfl⟩
    exact (P.commute x c d.unop).symm

theorem genuine_iff {x y : V} (hx : P.read x = 1) (hy : P.read y = 1) (g : G) :
    g ∈ (P.genuinePair p).solutions x y ↔ ∃ s, P.move g s x = y := by
  have hf : P.flip.read x = 1 := congrArg op hx
  have eq (a b : Cˣ) :
      (P.genuinePair p).move g (P.overUnits (ZMod p) hx a)
        (P.flip.overUnits (ZMod p) hf (turn b)) x =
        P.ρ.act g (P.left (P.right x a.val) b.val) := by
    refine ((P.genuinePair p).move_apply x g _ _).trans ?_
    rw [P.act_left,P.act_right]
    rfl
  rw [← P.two_units hx hy]
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨s,rfl⟩ := (P.overUnits (ZMod p) hx).surjective a
    obtain ⟨t,rfl⟩ := (P.flip.overUnits (ZMod p) hf).surjective b
    refine ⟨s,back t,?_⟩
    rwa [← eq,turn_back]
  rintro ⟨a,b,h⟩
  exact ⟨_,_,(eq a b).trans h⟩

end GI.Auxiliary.SingleExponential.Operators.Anchor
