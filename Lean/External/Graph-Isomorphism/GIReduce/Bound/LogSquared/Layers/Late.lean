module

public import GIReduce.Bound.LogSquared.Affine.RawPrice
public import GIReduce.Bound.Height.Routes.Interval

@[expose] public section

/-!
# Restoring the direct early upper call

The second-stage dialogue works over the original presentation. It
first obtains all pairs agreeing modulo the leftover, then imposes
the abelian comparison modulo the early perfect part, and finally
adjoins that part to the first projection. The calls are relabeled
without identifying distinct answers or discarding correlations.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine

open GI.Faithful.Layer GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact)
    (hd : 5 ≤ d)

inductive RawLateJob where
  | layer (q : (F.lateStage ht).Job)
  | affine (q : Raw.Item F hd)

namespace RawLateJob

variable {F ht hd}

abbrev Reply : F.RawLateJob ht hd → Type
  | .layer q => q.Reply
  | .affine q => q.Reply

def Good : (q : F.RawLateJob ht hd) → q.Reply → Prop
  | .layer q,r => q.Good r
  | .affine q,r => q.Good r

end RawLateJob

abbrev RawLateAnswers := ∀ q : F.RawLateJob ht hd, q.Reply

abbrev RawLateTree := Query (fun q : F.RawLateJob ht hd => q.Reply)

variable (fee : ℕ)

def rawLate : F.RawLateTree ht hd j.Reply :=
  (Query.reindex (Reply := RawLateJob.Reply) RawLateJob.layer (F.latePairs ht hd fee)).bind fun z =>
    (Query.reindex (Reply := RawLateJob.Reply) RawLateJob.affine (Raw.pairs F hd z)).bind fun y =>
      .charge fee (.done (upperReply j hd y (F.partSlice (some false))))

variable (f : F.RawLateAnswers ht hd)

def rawLayerAnswers : ∀ q : (F.lateStage ht).Job, q.Reply := fun q => f (.layer q)

def rawAffineAnswers : Raw.Replies F hd := fun q => f (.affine q)

def rawLateInput := (F.latePairs ht hd fee).run (F.rawLayerAnswers ht hd f)

def rawLateTrace := (F.latePairs ht hd fee).requests (F.rawLayerAnswers ht hd f)

def rawAffineTree := Raw.pairs F hd (F.rawLateInput ht hd fee f)

def rawAffineTrace := (F.rawAffineTree ht hd fee f).requests (F.rawAffineAnswers ht hd f)

theorem rawLate_requests :
    (F.rawLate ht hd fee).requests f =
      (F.rawLateTrace ht hd fee f).map RawLateJob.layer ++
        (F.rawAffineTrace ht hd fee f).map RawLateJob.affine := by
  simp only [rawLate,Query.requests_bind,Query.reindex_requests,Query.reindex_run,
    Query.requests,List.append_nil]
  rfl

theorem rawLate_run :
    (F.rawLate ht hd fee).run f = upperReply j hd
      ((F.rawAffineTree ht hd fee f).run (F.rawAffineAnswers ht hd f)) (F.partSlice (some false)) := by
  simp only [rawLate,Query.run_bind,Query.reindex_run,Query.run]
  rfl

theorem rawLate_good (hf : ∀ q ∈ (F.rawLate ht hd fee).requests f, q.Good (f q)) :
    ((F.earlyStage ht).upper).Good ((F.rawLate ht hd fee).run f) := by
  rw [F.rawLate_requests] at hf
  erw [F.rawLate_run]
  have hz := F.latePairs_valid ht hd fee (F.rawLayerAnswers ht hd f) (fun q hq =>
    hf _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩)))
  exact valid_upper j hd _ _ F.leftover_full (Raw.valid F.leftover_inside _ F.leftover_full F.abelianSeries
    (F.rawAffineAnswers ht hd f) hz (fun q hq =>
      hf _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))))

theorem rawLate_short : Tables.Compact j.degree ((F.rawLate ht hd fee).run f) := by
  rw [F.rawLate_run]
  exact upperReply_short _ _ _ _

end GI.Faithful.Ordinary.Frame
end
