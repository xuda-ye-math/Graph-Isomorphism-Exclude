module

public import GIReduce.Bound.Height.Second.LatePrice

@[expose] public section

/-!
# The complete two-stage structural dialogue

The early direct job is answered by the late dialogue on the original
frame. The early paired job is answered by a second late dialogue on
the original two-copy frame. A remaining job is either an actual row
problem, a final upper intersection or an elementary module request.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Faithful.Inflated GI.Faithful.Linked

variable {d k b : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)

inductive Remaining (k : ℕ) where
  | direct (q : F.LateJob ht hd k)
  | rows (w : GeneratorCoset (j.cover.group × j.cover.group))
  | double (z : GeneratorCoset F.Fiber)
      (q : (F.originalFrame z).LateJob (F.original_top ht z) hd k)

namespace Remaining

variable {F ht hd}

abbrev Reply : F.Remaining ht hd k → Type
  | .direct q => q.Reply
  | .rows w => Answer ((F.earlyStage ht).G w × (F.earlyStage ht).G w)
  | .double _ q => q.Reply

def Good : (q : F.Remaining ht hd k) → q.Reply → Prop
  | .direct q,r => q.Good r
  | .rows w,r => values r = (F.earlyStage ht).goal w
  | .double _ q,r => q.Good r

end Remaining

abbrev Services (k : ℕ) := ∀ q : F.Remaining ht hd k, q.Reply

abbrev Tree (k : ℕ) := Query (fun q : F.Remaining ht hd k => q.Reply)

variable (A : AffineSolver d k) (ha : A.Priced b) (fee : ℕ)

def resolve : (q : (F.earlyStage ht).Job) → F.Tree ht hd k q.Reply
  | .upper => Query.reindex (Reply := Remaining.Reply) Remaining.direct (F.late ht hd A ha fee)
  | .rows w => Query.request (Reply := Remaining.Reply)
    (Remaining.rows (F := F) (ht := ht) (hd := hd) (k := k) w)
  | .paired w y =>
    let z := (F.earlyStage ht).pack w y
    Query.reindex (Reply := Remaining.Reply) (Remaining.double z)
      ((F.originalFrame z).late (F.original_top ht z) hd A ha fee)

def layers : F.Tree ht hd k j.Reply :=
  (F.early ht fee).substitute (F.resolve ht hd A ha fee)

variable (f : F.Services ht hd k)

def simulated := Query.induced (F.resolve ht hd A ha fee) f

def earlyTrace := (F.early ht fee).requests (F.simulated ht hd A ha fee f)

theorem early_shape : (F.earlyStage ht).Shape (F.earlyTrace ht hd A ha fee f) :=
  (F.early_price ht fee (F.simulated ht hd A ha fee f)).2

theorem layers_requests :
    (F.layers ht hd A ha fee).requests f =
      (F.earlyTrace ht hd A ha fee f).flatMap (fun q => (F.resolve ht hd A ha fee q).requests f) :=
  Query.requests_substitute _ _ _

theorem layers_run :
    (F.layers ht hd A ha fee).run f = (F.early ht fee).run (F.simulated ht hd A ha fee f) :=
  Query.run_substitute _ _ _

theorem layers_short : Tables.Compact j.degree ((F.layers ht hd A ha fee).run f) := by
  rw [F.layers_run]
  exact F.early_short _ _ _

end GI.Faithful.Ordinary.Frame
