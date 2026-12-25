module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPeriod

@[expose] public section

/-!
# The matrix action of the paired group has central kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {T : Type} [Group T] {p w : ℕ}
variable (D : Paired T p w)

abbrev Paired.space := D.model.cover.I → D.model.field

def Paired.linear : D.model.cover.G →* (D.space ≃ₗ[D.model.field] D.space) :=
  let e := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv D.model.field D.space)
  e.toMonoidHom.comp D.model.cover.matrix

theorem Paired.faithful : Injective D.linear := by
  let e := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv D.model.field D.space)
  exact e.injective.comp D.model.cover.faithful

def Paired.action : LinearRight D.model.field D.position D.space :=
  Movement.right (D.linear.comp D.second)

theorem Paired.center_action (g : D.position) (h : ∀ v, D.action.act g v = v) :
    g ∈ center D.position := by
  apply D.central_second
  have he : D.linear (D.second g⁻¹) = 1 := LinearEquiv.ext h
  apply MonoidHom.mem_ker.mpr
  have ht := D.faithful (he.trans (map_one _).symm)
  rwa [map_inv,inv_eq_one] at ht

def Paired.dual : D.space ≃ Dual D.model.field D.space :=
  (Pi.basisFun D.model.field D.model.cover.I).toDualEquiv.toEquiv

theorem Paired.dim : finrank D.model.field D.space = D.model.dimension := by
  rw [finrank_eq_card_basis (Pi.basisFun D.model.field D.model.cover.I),
    ← Nat.card_eq_fintype_card,D.model.cover.dimension]

theorem Paired.width :
    finrank D.model.field D.space * Nat.clog 2 (Nat.card D.model.field) = w :=
  (congrArg (· * Nat.clog 2 (Nat.card D.model.field)) D.dim).trans D.model.cost

end Passive

end Mixed
end GI.LogSquared.Positions
end

