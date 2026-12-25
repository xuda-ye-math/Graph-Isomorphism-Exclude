module

public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Natural
public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Frame

@[expose] public section

/-!
# Working coordinates over a common extension field

A family of coordinates separating the fourth tensor space over the
working field also separates the original powers. The original field
controls the residual scalar, even when the extension has more roots
of unity.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open Module TensorProduct GI.FiniteAlgebra

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : Frame.{0,0} p P d)
    (D : Type*) [Field D] [Algebra N.powerBase.K D]

abbrev ExtendedFourth := FourthPower.Space D (D ⊗[N.powerBase.K] N.V)

def powerOver (x : N.V) : N.ExtendedFourth D :=
  FourthPower.tensor D ((1 : D) ⊗ₜ[N.powerBase.K] x)

def actionOver : LinearRight D N.G (N.ExtendedFourth D) :=
  FourthPower.diagonalFour (FourthPower.change D N.powerBase.representation)

theorem actionOver_power (g : N.G) (x : N.V) :
    (N.actionOver D).act g (N.powerOver D x) = N.powerOver D (N.action.act g x) :=
  FourthPower.diagonalFour_tensor _ g _

theorem actionOver_extend (g : N.G) (z : N.Fourth) :
    (N.actionOver D).act g (FourthPower.extend N.powerBase.K D N.V z) =
      FourthPower.extend N.powerBase.K D N.V (N.fourthAction.act g z) :=
  (FourthPower.distribute_act D N.powerBase.representation g 1 z).symm

theorem powerOver_eq (x : N.V) :
    N.powerOver D x = FourthPower.extend N.powerBase.K D N.V (N.power x) :=
  (FourthPower.extend_tensor _ _ _).symm

theorem powerOver_iff (x y : N.V) :
    N.powerOver D x = N.powerOver D y ↔ N.power x = N.power y :=
  FourthPower.extended_eq_iff N.powerBase.K D x y

theorem powerOver_commutant_iff (he : IsField (N.action.intertwiners ⊤)) (x y : N.V) :
    N.powerOver D x = N.powerOver D y ↔
      ∃ c : N.action.intertwiners ⊤, c^4 = 1 ∧ x = c.val y :=
  (N.powerOver_iff D x y).trans (N.power_commutant_iff he x y)

theorem powerOver_annihilator {x y : N.V} (eq : N.powerOver D x = N.powerOver D y) :
    N.action.annihilator x = N.action.annihilator y :=
  N.power_annihilator ((N.powerOver_iff D x y).mp eq)

theorem powerOver_dimension (hs : N.action.Simple) (hn : 0 < N.dimension) :
    finrank D (N.ExtendedFourth D) = N.action.weight ^ 4 := by
  exact (FourthPower.extended_dimension N.powerBase.K D N.V).trans
    (congrArg (fun n : ℕ => n ^ 4) (N.powerBase_dimension (N.commutant_field hs hn)))

theorem powerOver_separates {ι : Type*} {W : ι → Type*}
    (π : ∀ i, N.ExtendedFourth D → W i)
    (sep : Function.Injective (fun z i => π i z)) (x y : N.V) :
    (∀ i, π i (N.powerOver D x) = π i (N.powerOver D y)) ↔ N.power x = N.power y := by
  rw [← N.powerOver_iff D]
  exact ⟨fun e => sep (funext e),fun e i => congrArg (π i) e⟩

end GI.Vector.Affine.Frame
