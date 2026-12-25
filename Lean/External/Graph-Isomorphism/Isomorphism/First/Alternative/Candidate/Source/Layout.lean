module

public import Isomorphism.First.Alternative.Candidate.Source.Compile
public import Isomorphism.First.Alternative.Candidate.Source.Packet
public import Isomorphism.First.Alternative.Candidate.Dialogue

@[expose] public section

/-!
# Synchronous source layout for a large candidate expansion

The control compiler reserves three registers above the caller. The
first holds arbitrary source data saved across a request, the second
is the stop bit and the third holds the parent degree. The compiler
itself initializes and clears the degree counter.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Direct

def parent (k : ℕ) := 31+k

structure Context (k d : ℕ) where
  base : State
  ready : (inner k).prepared d base
  tail : Bits

variable {k d : ℕ}

def plain (word : Bits) : Stores (Context k d) :=
  fun a => registers.state a.base word a.tail

def live (degree : ℕ) (word : Bits) : Stores (Context k d) :=
  fun a => (plain word a).set (parent k) (ones degree)

theorem plain_free (a : Context k d) (word : Bits) (i : ℕ) (hi : 29+k ≤ i) :
    (plain word a).reg i = [] := by
  change ((a.base.set 0 word).set 28 a.tail).reg i = []
  rw [State.set_other _ (show i ≠ 28 by omega), State.set_other _ (show i ≠ 0 by omega)]
  exact a.ready.1.2 i (.inr (by omega))

theorem live_clean (a : Context k d) (n : ℕ) (word : Bits) :
    (live n word a).reg (buffer k).temp = [] := by
  rw [live,State.set_other _ (show (buffer k).temp ≠ parent k by
    change 30+k ≠ 31+k; omega)]
  exact plain_free a word _ (by change 29+k ≤ 30+k; omega)

def channel (k : ℕ) {p : Faithful.Parameters} (x : Faithful.Input d) (g : Replies p x) :
    Channel (Proposal p x) (Context k d) where
  saved := (buffer k).saved
  stop := (buffer k).temp
  apart := (buffer k).saved_temp
  request y := live x.degree y.val.payload.encode
  reply y := live x.degree (y.val.encodeReply (g y))
  request_clean _ a := live_clean a _ _
  reply_clean _ a := live_clean a _ _

def beginPacket (k : ℕ) := retain registers.slot (buffer k).saved (parent k)

def resumePacket (k : ℕ) := RAM.readUnary (buffer k).saved (parent k)

def finishPacket (k : ℕ) : Program :=
  .branch (.top (buffer k).temp)
    (prependUnary (parent k) (buffer k).saved)
    (.seq (clear (parent k)) (.op (.push registers.mode false)))

def wrap (k : ℕ) (B : Code) : Code :=
  ⟨.seq (beginPacket k) (.seq B.enter (finishPacket k)),
    .seq (resumePacket k) (.seq B.resume (finishPacket k))⟩

def lower (k : ℕ) (source : Block) : Code :=
  wrap k (compile (buffer k).saved (buffer k).temp source)

end GI.Graph.FirstPlans.Alternative.Candidate.Source
