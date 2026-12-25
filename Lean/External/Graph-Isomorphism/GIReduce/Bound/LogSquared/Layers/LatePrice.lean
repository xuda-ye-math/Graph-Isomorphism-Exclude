module

public import GIReduce.Bound.LogSquared.Layers.Late

@[expose] public section

/-!
# Arbitrary-trace estimates for a second-stage job

The second-stage structural jobs still have the three possible
shapes of one layer. The additional module orders multiply to
at most the order of the remaining abelian section.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine

open GI.Faithful.Layer GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)
    (fee : ℕ) (f : F.RawLateAnswers ht hd)

theorem rawLate_shape : (F.lateStage ht).Shape (F.rawLateTrace ht hd fee f) :=
  (F.latePairs_price ht hd fee (F.rawLayerAnswers ht hd f)).2

theorem rawAffine_product :
    ((F.rawAffineTrace ht hd fee f).map Raw.Item.order).prod ≤
      Nat.card ((F.partSlice (some false)).factor F.leftover) :=
  Raw.product F.leftover_inside _ F.leftover_full F.abelianSeries _

theorem rawAffine_count :
    (F.rawAffineTrace ht hd fee f).length *
      (d+2+Nat.clog 2 (j.single hd).measure)^0 ≤
      Nat.log 2 (Nat.card ((F.partSlice (some false)).factor F.leftover)) :=
  Raw.count F.leftover_inside _ F.leftover_full F.abelianSeries _

theorem rawLate_fee :
    (F.rawLate ht hd fee).localCost f =
      (F.latePairs ht hd fee).localCost (F.rawLayerAnswers ht hd f) +
        ((F.rawAffineTree ht hd fee f).localCost (F.rawAffineAnswers ht hd f) + fee) := by
  simp only [rawLate,Query.localCost_bind,Query.reindex_cost,Query.reindex_run,
    Query.localCost,Nat.add_zero]
  rfl

theorem rawLate_price :
    (F.rawLate ht hd fee).localCost f ≤
      6*fee + Raw.price d j.measure := by
  rw [F.rawLate_fee]
  have h := (F.latePairs_price ht hd fee (F.rawLayerAnswers ht hd f)).1
  have e : (F.rawAffineTree ht hd fee f).localCost (F.rawAffineAnswers ht hd f) ≤
      Raw.price d j.measure :=
    Raw.priced F hd _ _
  omega

theorem rawLate_count :
    ((F.rawLate ht hd fee).requests f).length ≤
      3 + (F.rawAffineTrace ht hd fee f).length := by
  have h := F.rawLate_shape ht hd fee f
  rw [F.rawLate_requests,List.length_append,List.length_map,List.length_map]
  apply Nat.add_le_add_right
  rcases h with h|⟨w,h|⟨z,h⟩⟩ <;> simp [h]

end GI.Faithful.Ordinary.Frame
end
