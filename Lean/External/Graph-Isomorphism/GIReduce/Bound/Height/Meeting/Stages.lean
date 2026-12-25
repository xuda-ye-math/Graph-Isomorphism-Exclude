module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Height.Meeting.Dispatch

@[expose] public section

/-!
# The two late continuations of an ordinary node

All positive restoration tickets are sent directly to the proved
smaller ordinary child of the current node. This rule also covers
a dialogue started inside its temporary two-copy presentation.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d a e : ℕ} {j u v : Internal d} {F : Frame j} {H : Frame u} {R : Frame v}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun z : R.Request c => z.val.Reply) y)

variable {k work calls : ℕ} {ht : F.Exact} {hd : 5 ≤ d}
    (ord : ExceptionalOrder.{0} d a) (models : GI.CFSG.Factors)
    (scope : R.Raised F p e) (grant : Raised.Grant a (copySize.substitute p) e r c v)
    (send : F.Sends D y a)

def lateWork (a operation N work fee : ℕ) (sc : Scales) :=
  work + 3*fee + 2*(Stage.exitWork a operation).eval sc.F N

def direct_late (w : GeneratorCoset (j.cover.group × j.cover.group))
    (J : (F.lateStage ht).Joined w) (P : (F.lateStage ht).Expanded go w J work calls) (fee : ℕ) :
    Piece go (lateWork a r.operation j.measure work fee (Scales.mk d)) (calls+2)
      (Open.late (F := F) (ht := ht) (hd := hd) (k := k) w) :=
  let s := F.lateStage ht
  let ports : s.JoinedPorts w J hd D y := fun t hn =>
    send t.frame (s.joined_edge w J ord models t (t.frame.unfinished_mass hd hn))
  s.joined_fragment go w J hd ord models (scope.after F.selfScope) grant ports P fee

def duplicate_late (z : GeneratorCoset F.Fiber)
    (w : GeneratorCoset ((F.originalPair z).cover.group × (F.originalPair z).cover.group))
    (J : ((F.originalFrame z).lateStage (F.original_top ht z)).Joined w)
    (P : ((F.originalFrame z).lateStage (F.original_top ht z)).Expanded go w J work calls)
    (fee : ℕ) :
    Piece go (lateWork a r.operation (F.originalPair z).measure work fee (Scales.mk d)) (calls+2)
      (Open.lateCopy (F := F) (ht := ht) (hd := hd) (k := k) z w) :=
  let s := (F.originalFrame z).lateStage (F.original_top ht z)
  let ports : s.JoinedPorts w J hd D y := fun t hn =>
    send t.frame (F.copy_joined_edge z s w J ord models t (t.frame.unfinished_mass hd hn))
  s.joined_fragment go w J hd ord models (scope.after (F.copyScope z)) grant ports P fee

end GI.Faithful.Ordinary.Frame
