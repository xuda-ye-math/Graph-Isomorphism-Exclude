module

public import GIReduce.LogSquared.Positions.ChartNode

@[expose] public section

/-!
# Boolean test for a row with all light arrows locked and one optional heavy lock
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

attribute [local instance] vectorEq heavyVectors formEq forms pointType
variable [Fintype ι] [DecidableEq S] (hi : Function.Injective η) (l : List S)
    (hl : listGroup l = ⊤)

def idleLight (g : S) :=
  decide (∀ i : Light A w u, (η g).val.outer i.val = i.val ∧ (η g).val.base i.val = 1)

omit [DecidableEq S] in
theorem idleLight_iff (g : S) :
    idleLight D η g = true ↔ g ∈ (light D η).ker := by
  rw [idleLight,decide_eq_true_eq,MonoidHom.mem_ker]
  constructor
  · intro he
    exact Wreath.ext (funext fun i => (he i).2)
      (Equiv.ext fun i => Subtype.ext (he i).1)
  intro he i
  exact ⟨congrArg (fun y => (y.outer i).val) he,congrArg (fun y => y.base i) he⟩

def optionalLock (g : S) : Option (Heavy A w u) → Bool
  | none => true
  | some i => decide ((η g).val.base i.val = 1)

def checkRow (v : (heavy D η fixedNames).Frame) (i : Option (Heavy A w u)) (g : S) :=
  (heavy D η fixedNames).rowMember (domain D η hi) l v g &&
    idleLight D η g && optionalLock D η g i

include hl in
theorem checkRow_iff (v : (heavy D η fixedNames).Frame) (i : Option (Heavy A w u)) (g : S) :
    checkRow D η fixedNames hi l v i g = true ↔
      g ∈ testRow (heavy D η fixedNames) (light D η) v i := by
  rw [checkRow,Bool.and_eq_true,Bool.and_eq_true,Named.rowMember_iff _ _ _ hl,idleLight_iff]
  cases i with
  | none => exact ⟨And.left,fun h => ⟨h,rfl⟩⟩
  | some i =>
    rw [optionalLock,decide_eq_true_eq,← heavy_idle D η fixedNames i g]
    apply and_congr_right'
    let ρ := ((heavy D η fixedNames).action i).vectors
    change (∀ v, ρ.act v g = v) ↔ g ∈ ρ.toPerm.ker
    rw [← Subgroup.inv_mem_iff,MonoidHom.mem_ker]
    constructor
    · exact fun h => Equiv.Perm.ext fun v => by rw [RightAction.toPerm_apply,inv_inv]; exact h v
    intro h v
    simpa only [RightAction.toPerm_apply,inv_inv,Equiv.Perm.one_apply] using
      DFunLike.congr_fun h v

end Chart

end Mixed
end GI.LogSquared.Positions
end

