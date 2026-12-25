module

public import GIReduce.LogSquared.Positions.SpanCoordinates

@[expose] public section

/-!
# Pulling back a target span to an unshifted product problem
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
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
attribute [local instance] pointType
open GI.FiniteAlgebra.Transport
variable {r : ℕ}

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) (U W : Submodule F V) (z : D.lifted.ambient)

def backSpan := W.map (R.move z 1).symm.toLinearMap

theorem align_iff (g : D.lifted.ambient) :
    R.aligns U W (g*z) ↔
      U.map (R.action.act g).toLinearMap = backSpan D R W z := by
  obtain ⟨d,hd⟩ := R.move_mul g z 1 1
  constructor
  · rintro ⟨c,hc⟩
    have he : U.map ((R.move g 1).trans (R.move z 1)).toLinearMap = W := by
      rw [hd,scalar_map D R U _ d,← scalar_map D R U _ c,hc]
    have h := carry_mul he (show W.map (R.move z 1).symm.toLinearMap =
      backSpan D R W z from rfl)
    have hh : ((R.move g 1).trans (R.move z 1)).trans (R.move z 1).symm = R.action.act g := by
      ext v
      rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
        R.move_basic]
    rwa [hh] at h
  intro hg
  rw [← R.move_basic] at hg
  refine ⟨d,?_⟩
  rw [← hd]
  exact carry_mul hg (carry_inv (show W.map (R.move z 1).symm.toLinearMap =
    backSpan D R W z from rfl))

def productSet : Set (HeavyProduct D) :=
  {g | U.map (R.action.act ((coordinates D).symm g).val).toLinearMap = W}

theorem image_product :
    (coordinates D).symm.toMonoidHom '' productSet D R U (backSpan D R W z) =
      R.alignSet (heavyCore D) U W z := by
  ext g
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (align_iff D R U W z _).mpr ht
  intro hg
  refine ⟨coordinates D g,?_,(coordinates D).symm_apply_apply _⟩
  change U.map (R.action.act ((coordinates D).symm (coordinates D g)).val).toLinearMap = _
  rw [MulEquiv.symm_apply_apply]
  exact (align_iff D R U W z _).mp hg

end Chart

end Mixed
end GI.LogSquared.Positions
end

