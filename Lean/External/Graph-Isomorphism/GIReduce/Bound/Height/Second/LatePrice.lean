module

public import GIReduce.Bound.Height.Second.Late

@[expose] public section

/-!
# Arbitrary-trace estimates for a second-stage job

The second-stage structural jobs still have the three possible
shapes of one layer. The additional module orders multiply to
at most the order of the remaining abelian section.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d k b : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)
    (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ) (f : F.LateAnswers ht hd k)

theorem late_shape : (F.lateStage ht).Shape (F.lateTrace ht hd fee f) :=
  (F.latePairs_price ht hd fee (F.layerAnswers ht hd f)).2

theorem affine_product :
    ((F.affineTrace ht hd A ha fee f).map Call.order).prod ≤
      Nat.card ((F.partSlice (some false)).factor F.leftover) :=
  F.abelianPairs_product ht hd A ha _ _

theorem affine_count :
    (F.affineTrace ht hd A ha fee f).length *
      (d+2+Nat.clog 2 (j.single hd).measure)^k ≤
      Nat.log 2 (Nat.card ((F.partSlice (some false)).factor F.leftover)) :=
  F.abelianPairs_count ht hd A ha _ _

theorem late_fee :
    (F.late ht hd A ha fee).localCost f =
      (F.latePairs ht hd fee).localCost (F.layerAnswers ht hd f) +
        ((F.affineTree ht hd A ha fee f).localCost (F.affineAnswers ht hd f) + fee) := by
  simp only [late,Query.localCost_bind,Query.reindex_cost,Query.reindex_run,
    Query.localCost,Nat.add_zero]
  rfl

theorem late_price :
    (F.late ht hd A ha fee).localCost f ≤
      6*fee + (Series.price b).eval (Scales.mk d).F j.measure := by
  rw [F.late_fee]
  have h := (F.latePairs_price ht hd fee (F.layerAnswers ht hd f)).1
  have e : (F.affineTree ht hd A ha fee f).localCost (F.affineAnswers ht hd f) ≤
      (Series.price b).eval (Scales.mk d).F j.measure :=
    F.abelianPairs_price ht hd A ha _ _
  omega

theorem late_count :
    ((F.late ht hd A ha fee).requests f).length ≤
      3 + (F.affineTrace ht hd A ha fee f).length := by
  have h := F.late_shape ht hd fee f
  rw [F.late_requests,List.length_append,List.length_map,List.length_map]
  apply Nat.add_le_add_right
  rcases h with h|⟨w,h|⟨z,h⟩⟩ <;> simp [h]

end GI.Faithful.Ordinary.Frame
