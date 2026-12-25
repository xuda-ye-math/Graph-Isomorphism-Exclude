module

public import GIReduce.LogSquared.Positions.TreeDualImageTrace
public import GIReduce.LogSquared.Positions.TreePassiveLeaf

@[expose] public section

/-!
# Enumerate only the surviving active image at the last level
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
open FrameTree.Levels Function
variable {p r W u m : ℕ} [Fact p.Prime] {Z α : Type}
    (l : Level p r W u Z α m) (i : l.round.index)

abbrev Level.stop := terminalGroup (actual (childRead l.pieces (l.round.task i)))

theorem Level.stop_index : (l.stop i).index ≤ 2^(65*u) := by
  classical
  let f := childRead l.pieces (l.round.task i)
  let _ := fun a => (l.pieces a).tag.pair.table
  let _ : ∀ a, Fintype (f a).range := fun _ => Fintype.ofFinite _
  exact (leaf_index (actual f) (fun a => Nat.clog 2 (Nat.card (f a).range))
    (fun _ => Nat.le_pow_clog (by decide) _)).trans
    (Nat.pow_le_pow_right (by decide) (l.valid i).2.2.2.2.2.1)

theorem Level.stop_last (hu : u ≤ envelope (r*W) (Nat.clog 2 r)) :
    (l.stop i).index ≤ 2^(65*W) := by
  refine (l.stop_index i).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_))
  apply hu.trans
  unfold FrameTree.Levels.envelope
  have h := Nat.le_pow_clog (by decide : 1 < 2) r
  simpa only [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))] using
    Nat.div_le_div_right (c := 2 ^ Nat.clog 2 r) (Nat.mul_le_mul_right W h)

def Level.toPassive :=
  (childPass l.pieces (l.round.task i)).rangeRestrict.comp (l.stop i).subtype

theorem Level.stop_injective : Injective (l.toPassive i) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  apply Subtype.ext
  exact child_joint _ _ x.val (MonoidHom.mem_ker.mp hx)
    (fun a => congrArg Subtype.val (congrFun (MonoidHom.mem_ker.mp x.property) a))

def Level.stopped : PassiveData (l.stop i) Z l.B :=
  restrictPassive (childData l.data l.pieces (l.round.task i)) _ (l.stop_injective i)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

