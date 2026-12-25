module

public import GIReduce.LogSquared.Coordinates.Row

@[expose] public section

/-!
# Reading the atom action inside the actual label stabilizer
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

abbrev ambient (i : C.activeSlots) (hi : compress C i) := (letterPerm C i hi).range

theorem preserve (i : C.activeSlots) (hi : compress C i) (g : SlotOrbit.Fix R.perm i)
    (j : Fin 4) (x : letters C i hi) :
    letterPerm C i hi (SlotOrbit.up C.activePerm R.group i g) x ∈ R.sets i hi j ↔
      x ∈ R.sets i hi j := by
  let k := SlotOrbit.up C.activePerm R.group i g
  have h := (simpleSlots C).preserve R.label (g := k.val)
    (R.fixed g.val) i hi (C.slot_fixed i k) j x
  change (letterMove C k.val i i (C.slot_fixed i k) hi hi).symm x ∈ R.sets i hi j ↔
    x ∈ R.sets i hi j at h
  rw [letterMove_stabilizer C i hi k] at h
  exact h

def stationary (i : C.activeSlots) (hi : compress C i) :
    SlotOrbit.Fix R.perm i →* Atoms.stabilizer (R.sets i hi) (ambient i hi) :=
  ((letterPerm C i hi).comp (SlotOrbit.up C.activePerm R.group i)).codRestrict _
    fun g => (Atoms.mem_stabilizer _ _ _).mpr ⟨⟨_,rfl⟩,R.preserve i hi g⟩

abbrev read (i : C.activeSlots) (hi : compress C i) :
    SlotOrbit.Fix R.perm i →* Atoms.formal (R.sets i hi) (ambient i hi) :=
  (Atoms.toFormal _ _).comp (R.stationary i hi)

abbrev J (i : R.Big) := ambient i.val (R.compressed i)
abbrev q (i : R.Big) := R.stationary i.val (R.compressed i)
abbrev branch := R.split.subgroup R.labels R.J R.q

theorem full (i : R.Big) :
    alternatingGroup (letters C i.val (R.compressed i)) ≤ R.J i :=
  letterPerm_full C _ _

abbrev factors : R.branch →* ∀ i, Atoms.Product (R.labels i) :=
  R.split.factors R.labels R.J R.q R.full

def membership (g : R.group) := Atoms.chosen R.labels R.J R.split.f
  (R.split.p R.labels R.J R.q) g

set_option maxHeartbeats 650000 in
theorem membership_iff (g : R.group) : R.membership g = true ↔ g ∈ R.branch :=
  Atoms.chosen_iff R.labels R.J R.split.f (R.split.p R.labels R.J R.q) g

theorem small_order (i : R.Small) (hi : compress C i.val) :
    Nat.card (Atoms.formal (R.sets i.val hi) (ambient i.val hi)) ≤
      2 ^ (1 + (Cutoff.threshold N.action.weight)^2) := by
  apply Atoms.small_order (d := Cutoff.slots N.action.weight)
  have h := R.small_test i hi
  change R.size i.val hi + 2 < Nat.clog 2 (Cutoff.slots N.action.weight + 2) at h
  exact (Nat.pow_pred_clog_lt_self 2 (by omega :
    1 < Cutoff.slots N.action.weight + 2)).le.trans' (Nat.pow_le_pow_right (by decide)
      (show R.size i.val hi ≤ _ by rw [Nat.pred_eq_sub_one]; omega))
end Row

end Native
end

end GI.LogSquared.Coordinates

