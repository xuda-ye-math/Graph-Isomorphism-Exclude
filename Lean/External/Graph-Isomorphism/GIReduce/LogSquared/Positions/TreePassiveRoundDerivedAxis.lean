module

public import GIReduce.LogSquared.Positions.TreePassiveRoundKept

@[expose] public section

/-!
# Perfect normal lifts from the actual terminal derived groups of pure preimages
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.Vector.Source
variable {B I : Type} [Group B] {T : I → Type} [∀ i, Group (T i)]
    (π : B →* ∀ i, T i) (hp : Surjective π) (m : ℕ) (i : I)

abbrev pureGroup := (GI.Vector.Source.project π (fun j => j ≠ i)).ker

def terminalAxis := Terminal.last (pureGroup π i) m

theorem terminal_le : terminalAxis π m i ≤ pureGroup π i :=
  Terminal.last_le _ _

theorem terminal_normal : (terminalAxis π m i).Normal := by
  unfold terminalAxis Terminal.last
  induction m with
  | zero =>
    rw [Subgroup.derivedSeries_zero,Subgroup.map_top,subtype_range]
    infer_instance
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ,map_commutator]
    exact @Subgroup.commutator_normal _ _ _ _ ih ih

theorem terminal_perfect [Finite B] (hb : Nat.card B ≤ 2^m) :
    Group.IsPerfect (terminalAxis π m i) :=
  Terminal.perfect _ _ ((pureGroup π i).card_le_card_group.trans hb)

def terminalRead := (coord π i).comp (terminalAxis π m i).subtype

include hp in
theorem terminal_onto [∀ j, Group.IsPerfect (T j)] : Surjective (terminalRead π m i) := by
  apply MonoidHom.range_eq_top.mp
  rw [terminalRead,MonoidHom.range_comp,subtype_range,terminalAxis,Terminal.last]
  induction m with
  | zero =>
    rw [Subgroup.derivedSeries_zero,Subgroup.map_top,subtype_range]
    exact Movement.pure_kernel π i hp
  | succ n ih =>
    rw [Subgroup.derivedSeries_succ,map_commutator,map_commutator,ih]
    exact commutator_eq_self

theorem terminal_single [DecidableEq I] (x : terminalAxis π m i) :
    π x.val = Pi.mulSingle i (terminalRead π m i x) := by
  funext j
  by_cases hj : j = i
  · subst j; rw [Pi.mulSingle_eq_same]; rfl
  rw [Pi.mulSingle_eq_of_ne hj]
  exact congrFun (MonoidHom.mem_ker.mp (terminal_le π m i x.property)) ⟨j,hj⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

