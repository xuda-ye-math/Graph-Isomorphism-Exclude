module

public import GIReduce.Vector.Affine.Principal.Chain

@[expose] public section

/-! # Domain and index bounds in the original dimension -/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

theorem abelian_mono {u v : ℕ} (hu : 0 < u) (h : u ≤ v) :
    abelianCap u ≤ abelianCap v := by
  have h' := Nat.pow_le_pow_left h 2
  exact (Nat.pow_le_pow_left h' _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos (hu.trans_le h)) (Nat.succ_le_succ (Nat.log_mono_right h')))

theorem width_mono (d a : ℕ) {u v : ℕ} (hu : 0 < u) (h : u ≤ v) :
    unitWidth d a u ≤ unitWidth d a v := by
  have := abelian_mono hu h
  unfold unitWidth
  omega

theorem fee_mono (d a R : ℕ) {u v : ℕ} (hu : 0 < u) (h : u ≤ v) :
    unitFee d a R u ≤ unitFee d a R v := by
  have := abelian_mono hu h
  exact Nat.mul_le_mul (by unfold unitBase; omega) (Nat.succ_le_succ (Nat.pow_le_pow_left h _))

theorem fee_pos (d a R m : ℕ) : 0 < unitFee d a R m :=
  Nat.mul_pos (by unfold unitBase; omega) (Nat.succ_pos _)

def domainBound (d a m : ℕ) := Nat.log 2 (m^2) * unitWidth d a m

def indexBound (d a R m : ℕ) := unitFee d a R m ^ Nat.log 2 (m^2)

namespace Chain

variable {a R : ℕ} [DecidableEq P] (C : N.Chain a R)

theorem size : C.packed.size ≤ domainBound d a N.dimension :=
  C.packed.width.trans (Nat.mul_le_mul C.slots (width_mono d a C.last.positive C.last.smaller))

theorem index : C.packed.packet.cover.index ≤ indexBound d a R N.dimension := by
  have hi := C.packed.index
  change Nat.card (⊤ : Subgroup C.last.child.G) ≤ _ at hi
  rw [Subgroup.card_top,← C.packed.packet.chosen.group.index_mul_card] at hi
  rw [LetterCover.index_eq]
  change (listGroup C.packed.packet.chosen.gens).index ≤ _
  rw [C.packed.packet.chosen.generated]
  refine (le_of_mul_le_mul_right hi Nat.card_pos).trans ?_
  exact (Nat.pow_le_pow_left (fee_mono d a R C.last.positive C.last.smaller) _).trans
    (Nat.pow_le_pow_right (fee_pos d a R N.dimension) C.slots)

end Chain
end GI.Vector.Affine.Frame
