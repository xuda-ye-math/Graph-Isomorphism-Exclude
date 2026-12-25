module

public import GITheory.Group.Services.Search.Piece
public import GITheory.Group.Semisimple.Family
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Select
public import GIMachine.Quartic.Affine.Twisted.Complete
public import Isomorphism.LogSquared.FrameRAM.PlaneRead

@[expose] public section

/-! # A semantic group for a list of invertible prime-field matrices -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine

/-- Only the displayed matrices are read. The subgroup they generate and its
permutation action provide the interpretation of the linear selector. -/
structure Moves (p : ℕ) [Fact p.Prime] where
  V : Type
  [add : AddCommGroup V]
  [space : Module (ZMod p) V]
  n : ℕ
  b : Basis (Fin n) (ZMod p) V
  steps : List (V ≃ₗ[ZMod p] V)

namespace Moves
attribute [instance] add space
variable {p : ℕ} [Fact p.Prime] (a : Moves p)

instance small : Module.Finite (ZMod p) a.V := Module.Finite.of_basis a.b
instance finite : Finite a.V := Module.finite_of_finite (ZMod p)
noncomputable instance points : Fintype a.V := Fintype.ofFinite _

abbrev labels := a.steps.map LinearEquiv.symm
abbrev group := listGroup a.labels
abbrev seeds := fullList a.group a.labels rfl
theorem generated : listGroup a.seeds = ⊤ := fullList_eq _ _ _
theorem expose : a.seeds.map a.group.subtype = a.labels := liftList_map _ _ _

def action : LinearRight (ZMod p) a.group a.V where
  act g := g.val.symm.toLinearMap
  act_one _ := rfl
  act_mul _ _ _ := rfl

def perm : a.group →* Equiv.Perm a.V where
  toFun g := g.val.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem faithful : Function.Injective a.perm :=
  fun _ _ e => Subtype.ext (LinearEquiv.ext fun x => DFunLike.congr_fun e x)

def frame : GI.Vector.Affine.Frame.{0,0,0} p a.V (Nat.card a.V) where
  G := a.group
  V := a.V
  π := RightAction.ofPerm a.perm
  faithful := by rw [RightAction.toPerm_ofPerm]; exact a.faithful
  points := Finset.univ.toList
  full := by simp
  gens := a.seeds
  generated := a.generated
  action := a.action
  coords := BasisRAM.axes a.b
  bounded := GammaHat.of_injective _ a.action.left.range.subtype_injective GI.Linear.gamma

def empty : Job a.frame where
  f _ := 0
  cocycle := fun _ _ => by simp
  target := 0

theorem dimension : a.frame.dimension = a.n :=
  a.frame.dimension_eq.trans ((finrank_eq_card_basis a.b).trans (Fintype.card_fin _))

end Moves

end Node

end GI.LogSquared.FrameRAM
end
