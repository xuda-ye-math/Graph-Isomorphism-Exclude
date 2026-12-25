module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.RosterBase
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Node

@[expose] public section

/-!
# A mixed presentation from local lists

All permutation and local generators are constructed using the
position list and the listed local groups. Repeating one fiber
for each of its positions keeps the length polynomial.
-/

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.RosterData

open GI.Position.Batches.Mixed

variable {G X ι : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    (Y : Layout G X ι) (t : ℕ) (positions : List X) (complete : ∀ x, x ∈ positions)
    (distinct : positions.Nodup) (localList : ∀ x, List (Y.locals (Y.color x)))
    (full : ∀ x g, g ∈ localList x) (sizes : ∀ x, Nat.card (Y.locals (Y.color x)) ≤ 2^t)

def build : RosterData Y t where
  positions := positions
  complete := complete
  distinct := distinct
  localList x := (localList x).dedup
  full x g := List.mem_dedup.mpr (full x g)
  sizes := sizes
  ambient := Y.generating positions (fun x => (localList x).dedup)
  ambient_top := Y.generating_top positions _ complete fun x g => List.mem_dedup.mpr (full x g)

theorem local_length (x : X) :
    ((build Y t positions complete distinct localList full sizes).localList x).length ≤ 2^t := by
  let := Fintype.ofList _ (full x)
  have h := sizes x
  rw [Nat.card_eq_fintype_card] at h
  exact (List.nodup_dedup _).length_le_card.trans h

theorem ambient_length :
    (build Y t positions complete distinct localList full sizes).ambient.length ≤
      Fintype.card X * (2^t + (Fintype.card X^3 + Fintype.card X^2)) := by
  let R := build Y t positions complete distinct localList full sizes
  have h := distinct.length_le_card
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  change (positions.flatMap fun x => (R.localList x).map (Y.single x) ++
    Y.fiberList (Y.color x) positions).length ≤ _
  apply Query.flatMap_length_le
  intro x _
  rw [List.length_append,List.length_map]
  exact Nat.add_le_add (local_length Y t positions complete distinct localList full sizes x)
    ((Y.fiberList_length _ positions).trans
      (Nat.add_le_add (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left h _)))

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.RosterData
