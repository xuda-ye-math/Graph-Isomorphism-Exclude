module

public import GIReduce.LogSquared.Positions.TreeCutArray

@[expose] public section

/-!
# Install a family of translated plans in the paired-product recursion
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Passive GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module GI.Service
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (P : ∀ M : minima Q, Power M)
    [Fintype I] [DecidableEq I] (ι : I → Index P)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    {X N W : Type} [Group N] [DecidableEq N] [Group.IsSolvable N] [Group W]
    [Fintype X] [DecidableEq X]
    (B : Subgroup v.q.H) (π : B →* W) (η : Paired.product D N →* W)
local notation "φ₀" => forward π η
local notation "A₀" => bridgeTask v B π η

variable {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    {e : ℕ} (a : Basis (Fin e) (ZMod p) F)

abbrev Translates (F : Type) [Field F] [Algebra (ZMod p) F] :=
  ∀ g : v.q.H, Plan (slotReply F p φ₀) (slotPrice F p φ₀)
    (mixedSet (A₀).action v.q.C v.q.x ((v.q.task.move g 1).symm v.q.y)) v.d

def installSlots (plans : Translates v P ι D B π η F) : FibrePlan v P ι D B π η where
  Job := Slot F p φ₀
  dim := slotPrice F p φ₀
  value := slotReply F p φ₀
  task := slotTask F p φ₀
  bases := slotBases F p φ₀ a
  scalar := slot_descends φ₀
  plan g := (plans g).program
  budget r g := (plans g).bound r

end Cut

end Mixed
end GI.LogSquared.Positions
end

