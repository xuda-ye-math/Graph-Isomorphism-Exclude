module

public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Base
public import GIReduce.Bound.Ordinary.TopPrincipal.FourthPower.Tensor
public import GITheory.Auxiliary.Residue.Tensor

@[expose] public section

/-!
# Genuine fourth-power action and the residual scalar

The action is the GI.Auxiliary.Residue.diagonal action on all four positions. Equality of
pure powers gives an actual fourth root of unity acting on the two
vectors. In particular it implies equality of operator annihilators.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open Module GI.FiniteAlgebra GI.Auxiliary.Residue

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] (N : Frame.{0,0} p P d)

abbrev Fourth := FourthPower.Space N.powerBase.K N.V

def power (x : N.V) : N.Fourth := FourthPower.tensor N.powerBase.K x

def fourthAction : LinearRight N.powerBase.K N.G N.Fourth :=
  let pair := GI.Auxiliary.Residue.diagonal N.powerBase.representation N.powerBase.representation
  GI.Auxiliary.Residue.diagonal pair pair

theorem fourthAction_power (g : N.G) (x : N.V) :
    N.fourthAction.act g (N.power x) = N.power (N.action.act g x) := by
  simp only [fourthAction,power,FourthPower.tensor,diagonal_pure,PowerBase.act]

theorem power_act (g : N.G) {x y : N.V} (h : N.power x = N.power y) :
    N.power (N.action.act g x) = N.power (N.action.act g y) := by
  rw [← N.fourthAction_power,← N.fourthAction_power,h]

theorem power_zero : N.power 0 = 0 := FourthPower.tensor_zero _

theorem power_eq_zero_iff (x : N.V) : N.power x = 0 ↔ x = 0 :=
  FourthPower.tensor_eq_zero_iff x

theorem power_eq_iff (x y : N.V) :
    N.power x = N.power y ↔ ∃ c : N.powerBase.K, c^4 = 1 ∧ x = c • y :=
  FourthPower.tensor_eq_iff x y

theorem power_commutant_iff (he : IsField (N.action.intertwiners ⊤)) (x y : N.V) :
    N.power x = N.power y ↔
      ∃ c : N.action.intertwiners ⊤, c^4 = 1 ∧ x = c.val y := by
  rw [N.power_eq_iff,N.powerBase_eq he]
  rfl

theorem power_annihilator {x y : N.V} (h : N.power x = N.power y) :
    N.action.annihilator x = N.action.annihilator y := by
  obtain ⟨c,hc,rfl⟩ := (N.power_eq_iff x y).mp h
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 4 ≠ 0)] at hc
    exact zero_ne_one hc
  ext a
  rw [N.action.mem_annihilator,N.action.mem_annihilator,N.powerBase.commute,
    smul_eq_zero,or_iff_right hn]

theorem fourth_dimension : finrank N.powerBase.K N.Fourth =
    finrank N.powerBase.K N.V ^ 4 := FourthPower.dimension _ _

theorem fourth_dimension_le : finrank N.powerBase.K N.Fourth ≤ N.dimension ^ 4 :=
  N.fourth_dimension.trans_le (Nat.pow_le_pow_left N.powerBase.dim_le _)

theorem fourth_dimension_simple (hs : N.action.Simple) (hn : 0 < N.dimension) :
    finrank N.powerBase.K N.Fourth = N.action.weight ^ 4 := by
  rw [N.fourth_dimension,N.powerBase_dimension (N.commutant_field hs hn)]

end GI.Vector.Affine.Frame
