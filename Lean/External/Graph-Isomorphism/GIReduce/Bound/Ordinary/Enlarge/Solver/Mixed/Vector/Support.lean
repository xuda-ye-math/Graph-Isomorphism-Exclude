module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Slot
public import GIReduce.Abelian.Types.Ordinary.Potential
public import GITheory.Abelian.Types.CopySize

@[expose] public section

/-!
# Actual supporter multiplicities at a principal equation

Even with overlapping slots and a correlated elementary section,
all supporting incidences together cost at most twice the actual
structural mass. Rounding each scalar to a whole bit is included.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types GI.Abelian.Preliminary
open GI.Faithful.Ordinary.Frame.Mixed
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k A : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F)

def multiplicity (a : q.Label F) := Nat.card ((q.effective F ha).Support a)

theorem multiplicity_pos (a : q.Label F) : 0 < q.multiplicity F ha a :=
  (q.effective F ha).support_pos a

theorem multiplicity_eq (a : q.Label F) : q.multiplicity F ha a =
    q.multiplicity F ha (q.baseType F) :=
  (q.effective F ha).support_card q.leaf.simple a (q.baseType F)

include hu in
theorem supported_budget (a : q.Label F) :
    q.multiplicity F ha a * q.principalMass F ≤ 2 * F.taskMass := by
  have h := (q.effective F ha).weighted q.leaf.simple a (Nat.clog 2 (B.characteristic U))
  rw [principalMass,q.type_count,← q.common_mass F a,typeWeight,← Nat.mul_assoc,
    ← Nat.mul_assoc]
  apply h.trans
  rw [Ordinary.Frame.taskMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (Slots.piece_bits (v := v) F B U q.entry.above i)
  exact Nat.mul_le_mul_right _ (Submodule.finrank_mono
    (Slots.moved_le (v := v) F B U q.entry.above hu i))

theorem principal_dominates : q.vectorMass F ≤ q.principalMass F :=
  Nat.le_mul_of_pos_left _ (q.type_count_pos F)

include hu in
theorem vector_budget (a : q.Label F) :
    q.multiplicity F ha a * q.vectorMass F ≤ 2 * F.taskMass :=
  (Nat.mul_le_mul_left _ (q.principal_dominates F)).trans (q.supported_budget F hu ha a)

theorem old_points (i : Fin F.m) :
    Nat.card ((q.localPoints F hu ha).Old i) ≤ F.slotWidth := by
  rw [Nat.card_eq_fintype_card]
  exact ((F.slotSize_card i).symm.le).trans (F.slot_le i)

theorem supported_site (a : q.Label F) :
    Nat.card ((q.localPoints F hu ha).Site a) ≤ q.multiplicity F ha a * F.slotWidth :=
  (q.localPoints F hu ha).site_bound a _ (q.old_points F hu ha)

theorem supported_chart :
    Nat.card (q.localPoints F hu ha).Carrier ≤
      (q.multiplicity F ha (q.baseType F) * F.slotWidth) * q.principalMass F := by
  have h := (q.localPoints F hu ha).width q.leaf.simple (q.baseType F) _ (q.old_points F hu ha)
  rw [principalMass,q.type_count,Nat.mul_comm]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (q.vector_pos F)))

end GI.Faithful.Ordinary.Elementary.Task
