module

public import GIReduce.LogSquared.Positions.ChartGrid
public import GIReduce.Position.Batches.Driver

@[expose] public section

/-!
# From the shifted batch table to the full relaxed coset and its source subgroup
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

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient) (r : ℕ)

def goal : Set S := {g | ∃ c : Cˣ, R.move (η g * z) c x = y}

theorem survives : goal D η R x y z ⊆ Matches (permute D η r) (grid D η R x y E z r) := by
  rw [matches_iff]
  exact fun _ h => contains D R x y E h

include fixedNames in
theorem coset :
    ∃ a : CosetAnswer S, a.solutions = {g | η g * z ∈ relaxed D R x y E r} := by
  rw [← matches_iff D η R x y E z r]
  exact matches_cosetAnswer (compatible D η fixedNames R x y E z r)

open MulOpposite

theorem target_eq :
    goal D η R x y z =
      mixedSet (R.action.comap η) C x ((R.move z 1).symm y) := by
  ext g
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨b,hb⟩ := R.move_inv z 1
    obtain ⟨a,ha⟩ := R.move_mul (η g * z) z⁻¹ c b
    rw [mul_inv_cancel_right,← hb] at ha
    refine ⟨a,?_⟩
    change R.move (η g) a x = _
    rw [← ha,LinearEquiv.trans_apply,hc]
  rintro ⟨a,ha⟩
  change R.move (η g) a x = _ at ha
  obtain ⟨b,hb⟩ := R.move_mul (η g) z a 1
  exact ⟨b,by rw [← hb,LinearEquiv.trans_apply,ha,LinearEquiv.apply_symm_apply]⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

