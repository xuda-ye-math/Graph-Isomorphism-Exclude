module

public import GIReduce.Bound.Ordinary.Elementary.Ledger
public import GIReduce.Bound.Inflation.Affine

@[expose] public section

/-!
# The small affine service at index zero

For an index of zero the cardinality bound is two, regardless of the
input size. The first bounded orbit traversal must then finish and
already returns a shortened coset in the original cover. This statement
concerns the vector space alone. The cover itself may be arbitrarily large.
-/

namespace GI.Faithful.Inflated.Two

open GI.Vector.Affine

variable {d p s k a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} (x : Job N)

omit [DecidableEq P] in
theorem card (h : AffineInput N 0 s) : Nat.card N.V ≤ 2 := by
  simpa only [pow_zero,pow_one] using h.2.2.1

omit [DecidableEq P] in
theorem not_wide (h : AffineInput N 0 s) : ¬ x.WideOrbit 2 := by
  intro hw
  have hs : Nat.card (Set.range x.f) ≤ Nat.card N.V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact (Nat.not_lt_of_ge (hs.trans (card h))) hw.source

def solve (h : AffineInput N 0 s) : x.Reply :=
  match x.probe 2 with
  | .inl result => result
  | .inr w => (not_wide x h w.down).elim

theorem completed (h : AffineInput N 0 s) : x.probe 2 = .inl (solve x h) := by
  unfold solve
  cases x.probe 2 with
  | inl => rfl
  | inr w => exact (not_wide x h w.down).elim

def solver (d : ℕ) : AffineSolver d 0 where
  run := by
    intro _ _ _ _ _ _ M y h
    exact (solve y h,M.orbitFee 2)

theorem priced (d : ℕ) (ha : 8 ≤ a) : (solver d).Priced a := by
  intro t q _ X _ _ M y h
  change M.orbitFee 2 ≤ _
  have ht : 16 ≤ t := h.1
  have hg : M.gens.length ≤ t^6 := h.2.2.2.2.2.2
  have h1 : 1 ≤ t^6 := Nat.one_le_pow _ _ (by omega : 0 < t)
  have h2 : 40 ≤ t^2 := (by decide : 40 ≤ (16 : ℕ)^2).trans (Nat.pow_le_pow_left ht 2)
  have hc : t ≤ projectedCap d t := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
  calc
    M.orbitFee 2 ≤ 40 * t^6 := by unfold GI.Vector.Affine.Frame.orbitFee; omega
    _ ≤ t^2 * t^6 := Nat.mul_le_mul_right _ h2
    _ = t^8 := (pow_add t 2 6).symm
    _ ≤ t^a := Nat.pow_le_pow_right (by omega) ha
    _ ≤ projectedCap d t ^ a := Nat.pow_le_pow_left hc a

/-- Positive indices keep the existing solver and its price. -/
def select : {k : ℕ} → AffineSolver d k → AffineSolver d k
  | 0, _ => solver d
  | _+1, L => L

theorem select_priced {L : AffineSolver d k} (ha : 8 ≤ a) (h : L.Priced a) :
    (select L).Priced a := by
  cases k with
  | zero => exact priced d ha
  | succ => exact h

end GI.Faithful.Inflated.Two
