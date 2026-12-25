module

public import GITheory.Vector.Source.Selection.Skipped.Tally
public import GITheory.Vector.Source.Permutation.LayerLog
public import GITheory.Vector.Source.Permutation.Products

@[expose] public section

/-!
# Minimum indices of the surviving factors

Specialize the multiset calculation to the minimum indices of
nonabelian simple factors. The same degree may occur in many layers.
-/

namespace GI.Vector.Source.Selection.Series

open Permutation

variable {G I : Type} [Group G] [LinearOrder I] (C : Series G I) {A S : Finset I}

theorem slot_noncomm (i : I) : ¬ IsMulCommutative (C.T i) :=
  fun h => top_ne_bot (Group.IsPerfect.commutator_eq_top.symm.trans
    ((commutator_eq_bot_iff (C.T i)).mpr h))

private theorem slot_weight (i : I) :
    indexWeight.get (C.T i) = {Simple.minIndex (C.T i)} := by
  simp [indexWeight,C.slot_noncomm i]

theorem selected_indices (h : C.Greedy A S) :
    indices (C.D S) = ∑ i ∈ S, C.r i • ({Simple.minIndex (C.T i)} : Multiset ℕ) :=
  indices.selected S C.T C.r (C.productEquiv h) (fun i _ => C.simple i)
    (fun i _ => C.slot_noncomm i)

variable [Finite G]

theorem layer_indices (i : I) :
    indices (C.upper i) = indices (C.lower i) +
      C.r i • ({Simple.minIndex (C.T i)} : Multiset ℕ) := by
  simpa only [indices,C.slot_weight] using C.layer_weight indexWeight i

theorem joint_indices (h : C.Greedy A S) (i : I) (hi : i ∈ A) :
    indices ((C.upper i).map (C.joint S).rangeRestrict) =
      indices ((C.lower i).map (C.joint S).rangeRestrict) +
        C.r i • ({Simple.minIndex (C.T i)} : Multiset ℕ) := by
  simpa only [indices,C.slot_weight] using C.joint_weight indexWeight h i hi

theorem active_indices (h : C.Greedy A S) :
    ∑ i ∈ A, C.r i • ({Simple.minIndex (C.T i)} : Multiset ℕ) ≤ indices (C.P S) := by
  simpa only [indices,C.slot_weight] using C.active_weight indexWeight h

theorem skipped (h : C.Greedy A S) :
    ∑ i ∈ A \ S, C.r i • ({Simple.minIndex (C.T i)} : Multiset ℕ) ≤
      indices (C.P S ⧸ C.D S) :=
  submultiset_skipped (C.D S) h.1 _ (C.selected_indices h).le (C.active_indices h)

end GI.Vector.Source.Selection.Series
