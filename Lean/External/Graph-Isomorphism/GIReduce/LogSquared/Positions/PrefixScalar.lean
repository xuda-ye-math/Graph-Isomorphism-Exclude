module

public import GIReduce.LogSquared.Positions.PrefixLinear
public import GIReduce.Position.Budget.Span

@[expose] public section

/-!
# Trivial corrections for scalar span transport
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
variable [Fintype ι] {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) {r : ℕ}
    (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤) (h : LinearLayout A w u r p)
    (t : (globalHeavy D).Frame × Option (Heavy A w u))

open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms pointType


omit [Fintype ι] in
theorem scalar_map (U : Submodule F V) (g : D.lifted.ambient) (d : Fˣ) :
    U.map (R.move g d).toLinearMap = U.map (R.move g 1).toLinearMap := by
  rw [R.move_basic]
  ext v
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨d.val • a,U.smul_mem _ ha,?_⟩
    exact map_smul (R.action.act g) d.val a
  rintro ⟨a,ha,rfl⟩
  refine ⟨(↑d⁻¹ : F) • a,U.smul_mem _ ha,?_⟩
  change d.val • R.action.act g ((↑d⁻¹ : F) • a) = R.action.act g a
  rw [map_smul,smul_smul,d.mul_inv,one_smul]

def ones : Choices D R x := fun _ =>
  { coeff := fun _ => 1
    identity := rfl
    carries := fun g => by
      obtain ⟨d,hd⟩ := g.property.2
      exact (scalar_map D R _ _ d).symm.trans hd }

def spanRequest := R.alignSet (batch D B.val) (spaceAt D R x B) (targetSpace D R y z J)
  (η q.rep*z)

omit [Fintype ι] in
theorem spanRequest_eq : spanRequest D η R x y z B J q = aligners D η R x y z B J q := by
  ext m
  change R.aligns _ _ (m.val*(η q.rep*z)) ↔ R.aligns _ _ (m.val*η q.rep*z)
  rw [mul_assoc]

end Chart

end Mixed
end GI.LogSquared.Positions
end

