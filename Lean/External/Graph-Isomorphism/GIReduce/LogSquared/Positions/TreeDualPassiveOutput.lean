module

public import GIReduce.LogSquared.Positions.TreeDualPassiveAppend

@[expose] public section

/-!
# The trimmed passive action is faithful and keeps its original solvable permutation
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function
variable {p r : ℕ} {I J Y P Q : Type} [Group P] [Group Q]
    {B : I → PassiveFactor p r} {C : J → PassiveFactor p r}

variable (D : PassiveData P Y B)

def terminalMap : P →* Full (fun i : Supported B => (B i.val).G) Y :=
  ((omitZero B).comp (MonoidHom.pi D.factor)).prod D.base

theorem terminal_injective : Injective (terminalMap D) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  obtain ⟨hf,hb⟩ := Prod.ext_iff.mp (MonoidHom.mem_ker.mp hx)
  have he : MonoidHom.pi D.factor x = 1 :=
    omitZero_injective B (hf.trans (map_one _).symm)
  exact mem_bot.mpr (D.joint x hb (congrFun he))

variable [Fintype I] [Fintype (Supported B)] {W : ℕ}
    (hr : 0 < r) (hw : (∑ i, passiveWidth (B i)) ≤ W)

def terminalInput : P →* Full (terminalFamily B hr hw).T Y :=
  terminalMap D

theorem terminal_faithful : Injective (terminalInput D hr hw) :=
  terminal_injective D

theorem terminal_base : (MonoidHom.snd _ _).comp (terminalInput D hr hw) = D.base := rfl

theorem terminal_base_solvable : Group.IsSolvable (perm (terminalInput D hr hw)).toPerm.range := by
  rw [perm,RightAction.toPerm_ofPerm,terminal_base]
  exact D.solvable

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

