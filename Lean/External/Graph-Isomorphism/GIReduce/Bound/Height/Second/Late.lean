module

public import GIReduce.Bound.Height.Second.Drop
public import GIReduce.Bound.Ordinary.Elementary.Leftover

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

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d k b : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact)
    (hd : 5 ≤ d)

inductive LateJob (k : ℕ) where
  | layer (q : (F.lateStage ht).Job)
  | affine (q : Call F hd k)

namespace LateJob

variable {F ht hd}

abbrev Reply : F.LateJob ht hd k → Type
  | .layer q => q.Reply
  | .affine q => q.Reply

def Good : (q : F.LateJob ht hd k) → q.Reply → Prop
  | .layer q,r => q.Good r
  | .affine q,r => q.Good r

end LateJob

abbrev LateAnswers (k : ℕ) := ∀ q : F.LateJob ht hd k, q.Reply

abbrev LateTree (k : ℕ) := Query (fun q : F.LateJob ht hd k => q.Reply)

variable (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)

def late : F.LateTree ht hd k j.Reply :=
  (Query.reindex (Reply := LateJob.Reply) LateJob.layer (F.latePairs ht hd fee)).bind fun z =>
    (Query.reindex (Reply := LateJob.Reply) LateJob.affine (F.abelianPairs ht hd A ha z)).bind fun y =>
      .charge fee (.done (upperReply j hd y (F.partSlice (some false))))

variable (f : F.LateAnswers ht hd k)

def layerAnswers : ∀ q : (F.lateStage ht).Job, q.Reply := fun q => f (.layer q)

def affineAnswers : Call.Answers F hd k := fun q => f (.affine q)

def lateInput := (F.latePairs ht hd fee).run (F.layerAnswers ht hd f)

def lateTrace := (F.latePairs ht hd fee).requests (F.layerAnswers ht hd f)

def affineTree := F.abelianPairs ht hd A ha (F.lateInput ht hd fee f)

def affineTrace := (F.affineTree ht hd A ha fee f).requests (F.affineAnswers ht hd f)

theorem late_requests :
    (F.late ht hd A ha fee).requests f =
      (F.lateTrace ht hd fee f).map LateJob.layer ++
        (F.affineTrace ht hd A ha fee f).map LateJob.affine := by
  simp only [late,Query.requests_bind,Query.reindex_requests,Query.reindex_run,
    Query.requests,List.append_nil]
  rfl

theorem late_run :
    (F.late ht hd A ha fee).run f = upperReply j hd
      ((F.affineTree ht hd A ha fee f).run (F.affineAnswers ht hd f)) (F.partSlice (some false)) := by
  simp only [late,Query.run_bind,Query.reindex_run,Query.run]
  rfl

theorem late_good (hf : ∀ q ∈ (F.late ht hd A ha fee).requests f, q.Good (f q)) :
    ((F.earlyStage ht).upper).Good ((F.late ht hd A ha fee).run f) := by
  rw [F.late_requests] at hf
  erw [F.late_run]
  have hz := F.latePairs_valid ht hd fee (F.layerAnswers ht hd f) (fun q hq =>
    hf _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩)))
  exact valid_upper j hd _ _ F.leftover_full (F.abelianPairs_valid ht hd A ha _
    (F.affineAnswers ht hd f) hz (fun q hq =>
      hf _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))))

theorem late_short : Tables.Compact j.degree ((F.late ht hd A ha fee).run f) := by
  rw [F.late_run]
  exact upperReply_short _ _ _ _

end GI.Faithful.Ordinary.Frame
