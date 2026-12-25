module

public import GIReduce.Bound.Height.Late.Available

@[expose] public section

/-!
# A single comparison service for both late cases

The comparison sees the actual aligned sides built by the upper
job. It can use the same service and ordinary ports on either
entry frame. Once supplied, the two late continuations require
no additional structural, price or restoration hypotheses.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Raised.Late

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d k : ℕ} {j u v : Internal d} {R : Frame j} {F : Frame u} {H : Frame v}
    {t : Plan} {hd : 5 ≤ d} {ht : F.Exact}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun z : R.Request t.rules => z.val.Reply) y)
    (S : t.Services hd k) (table : Rules)

abbrev Compared (H : Frame v) (he : H.Exact)
    (w : GeneratorCoset (v.cover.group × v.cover.group)) :=
  let s := H.lateStage he
  s.Expanded go w (s.joined w S.models S.estimates) (work table j) (calls table j)

abbrev Supplier (F : Frame u) :=
  ∀ {v : Internal d} (H : Frame v) (he : H.Exact), F.Entry H →
    R.Raised H (domain t) t.depth → ∀ w, Compared go S table H he w

variable {go S table}

def direct (h : Available t table j) (scope : R.Raised F t.domain t.depth)
    (send : F.Sends D y t.a) (P : Supplier go S table F)
    (w : GeneratorCoset (u.cover.group × u.cover.group)) :
    Piece go (work t.other j) (calls t.other j)
      (Open.late (F := F) (ht := ht) (hd := hd) (k := k) w) :=
  let s := F.lateStage ht
  let hs := scope.after F.selfScope
  let a := P F ht F.direct_entry hs w
  (direct_late go S.order S.models scope h.permit send w (s.joined w S.models S.estimates)
    a (t.fee.eval (Scales.mk d).F u.measure)).price (h.cost hd hs) h.count

def duplicate (h : Available t table j) (scope : R.Raised F t.domain t.depth)
    (send : F.Sends D y t.a) (P : Supplier go S table F)
    (z : GeneratorCoset F.Fiber)
    (w : GeneratorCoset ((F.originalPair z).cover.group × (F.originalPair z).cover.group)) :
    Piece go (work t.other j) (calls t.other j)
      (Open.lateCopy (F := F) (ht := ht) (hd := hd) (k := k) z w) :=
  let K := F.originalFrame z
  let he := F.original_top ht z
  let s := K.lateStage he
  let hs := scope.after (F.copyScope z)
  let a := P K he (F.duplicate_entry z) hs w
  (duplicate_late go S.order S.models scope h.permit send z w (s.joined w S.models S.estimates)
    a (t.fee.eval (Scales.mk d).F (F.originalPair z).measure)).price (h.cost hd hs) h.count

end GI.Faithful.Ordinary.Frame.Raised.Late
