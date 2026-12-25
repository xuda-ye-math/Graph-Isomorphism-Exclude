module

public import Isomorphism.First.Quartic.Large.Exact
public import Isomorphism.First.Alternative.Short.Second.Visible

@[expose] public section

/-!
# One ordinary source format for the two quartic passes

Both input words contain the partition key, the installed vector and
the internal presentation. A short request carries the measure of that
presentation. This allows the second pass to use it in the projection,
and the first pass can discard the field before internalization.
-/

noncomputable section

namespace GI.Quartic.Large

open GI.RAM GI.Faithful
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Channel Context Eval live live_clean)
open GI.Graph.FirstPlans.Alternative.Promoted (held)

variable {d : ℕ}

def shortWord {j : Internal d} (F : Ordinary.Frame j) :=
  FrameTable.Promotion.wrap (FrameTable.Promotion.key F.owner)
    (FrameTable.installedVector F) j.payload.encode

def shortChannel (k n : ℕ) {j : Internal d} {c : Ordinary.Rules} (F : Ordinary.Frame j)
    (f : ∀ z : F.Request c, z.val.Reply) : Channel (F.Request c) (Context k d) where
  saved := (buffer k).saved
  stop := (buffer k).temp
  apart := (buffer k).saved_temp
  request z := live n (ShortRead.Second.question j.measure z.val)
  reply z := live n (z.val.wireReply (f z))
  request_clean _ a := live_clean a _ _
  reply_clean _ a := live_clean a _ _

theorem shortWord_terminal {x : Faithful.Input d} (t : Terminal x cutMonomial) :
    shortWord t.frame = FrameTable.Promotion.output t := rfl

theorem shortWord_whole (j : Internal d) :
    shortWord (Ordinary.whole j) = FrameTable.Single.word j := rfl

/-- A single source block operating on compact exact frames. Its local
bound depends only on the visible input and the ordinary computation.
The saved word from the calling frame must survive the entire run. -/
structure ShortBlock (k : ℕ) {c : Ordinary.Rules} (S : Solvers c) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (n : ℕ) (j : Internal d) (F : Ordinary.Frame j)
      (he : F.Exact), j.Compact →
    ∀ (f : ∀ z : F.Request c, z.val.Reply) (L : ℕ),
    let q := (S d hd).expand j F he
    (∀ z : F.Request c, z.val.Good (f z)) →
    (∀ z ∈ q.requests f, (z.val.wireReply (f z)).length ≤ L) →
    ∀ w : Bits,
    ∃ m, Eval (shortChannel k n F f) code (held n (shortWord F) w)
      (held n (j.encodeReply (q.run f)) w) (q.requests f) m ∧
      m ≤ A*(n+2+d+(shortWord F).length+q.localCost f+(q.requests f).length+L+w.length)^b

end GI.Quartic.Large
