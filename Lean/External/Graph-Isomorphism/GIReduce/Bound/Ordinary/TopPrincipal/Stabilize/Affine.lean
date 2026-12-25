module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Line

@[expose] public section

/-!
# An affine scalar equation on the coefficient field

The source subgroup acts on the field by right multiplication.
Its image is abelian in every characteristic. Restricting scalars
to the prime field gives an input of dimension equal to the field
degree and keeps the original faithful permutation domain.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.Hit

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

variable {p d k n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}
    {C : Chart N} {i : Fin C.count} {F V : Type} [Field F] [DecidableEq F] [Algebra (ZMod p) F]
    [AddCommGroup V] [Module F V] {A : C.Action i F V} {v w : V} (z : A.Hit v w)
    (e : Basis (Fin n) F V)

def linear : LinearRight (ZMod p) z.S F where
  act g := LinearMap.mulRight (ZMod p) (z.multiplier e g)
  act_one x := by rw [LinearMap.mulRight_apply,z.one,mul_one]
  act_mul g h x := by simp only [LinearMap.mulRight_apply,z.mul,mul_assoc]

theorem solvable : Group.IsSolvable (z.linear e).left.range := by
  apply Group.isSolvable_of_comm
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change x * z.multiplier e h⁻¹ * z.multiplier e g⁻¹ =
    x * z.multiplier e g⁻¹ * z.multiplier e h⁻¹
  exact mul_right_comm _ _ _

variable [Finite F] (B : Basis (Fin k) (ZMod p) F)

def frame : Dispatch.Frame p P where
  G := z.S
  V := F
  π := N.π.comap ((C.labels.stabilizer i).subtype.comp z.S.subtype)
  faithful := fun _ _ h => Subtype.ext (Subtype.ext (N.faithful h))
  points := N.points
  full := N.full
  gens := asMembers z.S z.coset.generators rfl
  generated := asMembers_generated _ _ _
  action := z.linear e
  coords := Coordinates.fromBasis B
  solvable := z.solvable e

theorem dimension : (z.frame e B).dimension = k := by
  rw [Dispatch.Frame.dimension_eq]
  exact (finrank_eq_card_basis B).trans (Fintype.card_fin k)

def equation : Dispatch.Affine (z.frame e B) where
  f g := (z.multiplier e g - 1 : F)
  cocycle g h := by
    change z.multiplier e (g*h) - 1 =
      (z.multiplier e g - 1) * z.multiplier e h + (z.multiplier e h - 1)
    erw [z.mul e g h,sub_mul,one_mul,sub_add_sub_cancel]
  target := (ratio e v z.target - 1 : F)

theorem equation_iff (g : z.S) :
    g ∈ (z.equation e B).solutions ↔ A.ρ.act (g.val*z.coset.rep) v = w := by
  change z.multiplier e g - 1 = ratio e v z.target - 1 ↔
    A.ρ.vectors.act v (g.val*z.coset.rep) = w
  rw [sub_left_inj,RightAction.act_mul,RightAction.act_eq_iff]
  apply Iff.trans _ eq_comm
  change z.multiplier e g = ratio e v z.target ↔ A.ρ.act g.val v = z.target
  exact ⟨fun h => (z.action e g).trans ((congrArg (· • v) h).trans (z.target_eq e).symm),
    fun h => congrArg (ratio e v) h⟩

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.Hit
