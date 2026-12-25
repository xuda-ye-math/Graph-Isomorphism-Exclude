module

public import GIReduce.LogSquared.Positions.ChartCells

@[expose] public section

/-!
# The computed join stabilizes the source up to a coefficient unit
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

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x)

def line : Subgroup S where
  carrier := {g | ∃ c : Cˣ, R.move (η g) c x = x}
  one_mem' := by
    refine ⟨1,?_⟩
    rw [map_one,R.move_id]
    rfl
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨c,hc⟩ := R.move_mul (η g) (η h) a b
    refine ⟨c,?_⟩
    rw [map_mul,← hc,LinearEquiv.trans_apply,ha,hb]
  inv_mem' := by
    rintro g ⟨a,ha⟩
    obtain ⟨c,hc⟩ := R.move_inv (η g) a
    refine ⟨c,?_⟩
    rw [map_inv,← hc]
    exact (LinearEquiv.symm_apply_eq _).mpr ha.symm

theorem stabilized [Finite D.lifted.ambient] [Finite F]
    [FiniteDimensional F C] [FiniteDimensional F V]
    (hc : D.lifted.LocalCommutes R) {z : D.lifted.ambient}
    (hr : ∀ g, η g * z ∈ relaxed D R x y E r) :
    core D η fixedNames r ≤ line D η R x := by
  refine iSup_le fun P => iSup_le fun hp => iSup_le fun hs => ?_
  let B := (slots (light D η)).support P
  have hz := hr 1
  rw [map_one,one_mul] at hz
  have hm := supported D η fixedNames P
  apply correct D η fixedNames R (names D B) (E B) P hp hm
    (x := source D R x B) rfl (commute D R hc B) (hz B hs)
  intro g hg
  have h := hr g B hs
  rw [RightAction.act_mul,within_fixed D.lifted.action (region B) (hm g hg).1] at h
  exact h

end Chart

end Mixed
end GI.LogSquared.Positions
end

