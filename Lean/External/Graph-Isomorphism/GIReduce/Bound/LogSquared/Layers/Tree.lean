module

public import GIReduce.Bound.LogSquared.Layers.LatePrice

@[expose] public section

/-!
# The complete two-stage structural dialogue

The early direct job is answered by the late dialogue on the original
frame. The early paired job is answered by a second late dialogue on
the original two-copy frame. A remaining job is either an actual row
problem, a final upper intersection or an elementary module request.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine

open GI.Faithful.Layer GI.Faithful.Inflated GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)

inductive RawRemaining where
  | direct (q : F.RawLateJob ht hd)
  | rows (w : GeneratorCoset (j.cover.group × j.cover.group))
  | double (z : GeneratorCoset F.Fiber)
      (q : (F.originalFrame z).RawLateJob (F.original_top ht z) hd)

namespace RawRemaining

variable {F ht hd}

abbrev Reply : F.RawRemaining ht hd → Type
  | .direct q => q.Reply
  | .rows w => Answer ((F.earlyStage ht).G w × (F.earlyStage ht).G w)
  | .double _ q => q.Reply

def Good : (q : F.RawRemaining ht hd) → q.Reply → Prop
  | .direct q,r => q.Good r
  | .rows w,r => values r = (F.earlyStage ht).goal w
  | .double _ q,r => q.Good r

end RawRemaining

abbrev RawServices := ∀ q : F.RawRemaining ht hd, q.Reply

abbrev RawTree := Query (fun q : F.RawRemaining ht hd => q.Reply)

variable (fee : ℕ)

def rawResolve : (q : (F.earlyStage ht).Job) → F.RawTree ht hd q.Reply
  | .upper => Query.reindex (Reply := RawRemaining.Reply) RawRemaining.direct (F.rawLate ht hd fee)
  | .rows w => Query.request (Reply := RawRemaining.Reply)
    (RawRemaining.rows (F := F) (ht := ht) (hd := hd) w)
  | .paired w y =>
    let z := (F.earlyStage ht).pack w y
    Query.reindex (Reply := RawRemaining.Reply) (RawRemaining.double z)
      ((F.originalFrame z).rawLate (F.original_top ht z) hd fee)

def rawLayers : F.RawTree ht hd j.Reply :=
  (F.early ht fee).substitute (F.rawResolve ht hd fee)

variable (f : F.RawServices ht hd)

def rawSimulated := Query.induced (F.rawResolve ht hd fee) f

def rawEarlyTrace := (F.early ht fee).requests (F.rawSimulated ht hd fee f)

theorem rawEarly_shape : (F.earlyStage ht).Shape (F.rawEarlyTrace ht hd fee f) :=
  (F.early_price ht fee (F.rawSimulated ht hd fee f)).2

theorem rawLayers_requests :
    (F.rawLayers ht hd fee).requests f =
      (F.rawEarlyTrace ht hd fee f).flatMap (fun q => (F.rawResolve ht hd fee q).requests f) :=
  Query.requests_substitute _ _ _

theorem rawLayers_run :
    (F.rawLayers ht hd fee).run f = (F.early ht fee).run (F.rawSimulated ht hd fee f) :=
  Query.run_substitute _ _ _

theorem rawLayers_short : Tables.Compact j.degree ((F.rawLayers ht hd fee).run f) := by
  rw [F.rawLayers_run]
  exact F.early_short _ _ _

end GI.Faithful.Ordinary.Frame
end
