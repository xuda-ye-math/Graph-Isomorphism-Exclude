module

public import GITheory.LogSquared.Positions.BandNames
public import GIReduce.LogSquared.Coordinates.AtlasRoster

@[expose] public section

/-!
# Reading an actual local matrix from the ambient direct product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

abbrev space (i : ι) := (D.chart i).I → (D.chart i).F

def linear (i : ι) : D.groups i →* (space D i ≃ₗ[(D.chart i).F] space D i) :=
  let e := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (D.chart i).F (space D i))
  e.toMonoidHom.comp (D.chart i).matrix

def localAction (i : ι) : LinearRight (D.chart i).F D.Base (space D i) :=
  Movement.right ((linear D i).comp (Pi.evalMonoidHom _ i))

theorem faithful (i : ι) : Function.Injective (linear D i) := by
  let e := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (D.chart i).F (space D i))
  exact e.injective.comp (D.chart i).faithful

theorem read (i : ι) {b : D.Base} (hb : b ∈ D.lifted.locals i) (hn : b ≠ 1) :
    ∃ v, (localAction D i).act b v ≠ v := by
  by_contra! h
  have he : linear D i ((b i)⁻¹) = 1 := LinearEquiv.ext h
  have ht := inv_eq_one.mp (faithful D i (he.trans (map_one _).symm))
  apply hn
  obtain ⟨g,rfl⟩ := hb
  change LocalProduct.insert D.groups i g i = 1 at ht
  rw [LocalProduct.extract] at ht
  rw [ht,map_one]

theorem vectors (i : ι) : Nat.card (space D i) ≤ 2^(w i) := by
  rw [← D.heavy_weight i,space,Nat.card_fun,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem dimension (i : ι) : finrank (D.chart i).F (space D i) ≤ w i := by
  refine le_trans ?_ (D.heavy_weight i).le
  rw [finrank_pi,Nat.card_eq_fintype_card]
  exact Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide) Finite.one_lt_card)

end Chart

end Mixed
end GI.LogSquared.Positions
end

