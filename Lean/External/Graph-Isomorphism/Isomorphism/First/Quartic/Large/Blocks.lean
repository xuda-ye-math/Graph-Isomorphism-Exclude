module

public import Isomorphism.First.Quartic.Large.Services
public import Isomorphism.First.Alternative.Ordinary.Compose
public import Isomorphism.First.Alternative.Kernel.Selector
public import Isomorphism.First.Alternative.Labels.Key

@[expose] public section

/-!
# Two ordinary blocks on the quartic request channel

The prefix stabilizer and canonical labels give a fixed partitioner.
The first synchronous block takes its promoted frame. Each internal
request goes through the single-frame encoder before running the second
block, which preserves the saved word belonging to the first block.
-/

noncomputable section

namespace GI.Quartic.Large

open GI.RAM
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Channel Context Eval live live_clean)
open GI.Graph.FirstPlans.Alternative.Promoted
  (Partitioner Sample producer prefixSelector held held_clean whole_entry sum_bound pairCode)

variable {k d : ℕ} {p : Faithful.Parameters}

def partition (k : ℕ) : Partitioner k prefixSelector :=
  producer k (FrameTable.Promotion.labels (d := Sample.d) (x := Sample.x)
    Sample.hd Sample.hs (First.Restrict.input Sample.payload))

def blocks (k : ℕ) (first second : Block) :=
  Block.seq (.basic (partition k).entry) (pairCode first second)

abbrev Responses (p : Faithful.Parameters) (x : Faithful.Input d) :=
  ∀ j : First p x, j.val.Reply

def firstChannel (k : ℕ) (x : Faithful.Input d) (f : Responses p x) :
    Channel (First p x) (Context k d) where
  saved := (buffer k).saved
  stop := (buffer k).temp
  apart := (buffer k).saved_temp
  request j := live x.degree j.val.payload.encode
  reply j := live x.degree (j.val.encodeReply (f j))
  request_clean _ a := live_clean a _ _
  reply_clean _ a := live_clean a _ _

abbrev FirstPlan (p : Faithful.Parameters) :=
  ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree),
    Query (fun j : First p x => j.val.Reply) (prefixSelector.choose hd x hs).promote.Reply

abbrev SecondPlan (p : Faithful.Parameters) :=
  ∀ d, 5 ≤ d → ∀ (x : Faithful.Input d) (j : First p x),
    Query (fun y : Proposal p x => y.val.Reply) j.val.Reply

structure FirstBlock (k : ℕ) {p : Faithful.Parameters} (T : FirstPlan p) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree),
    requestScale d < x.degree + 2 → ∀ f : Responses p x,
    (∀ j : First p x, j.val.Good (f j)) →
    let t := prefixSelector.choose hd x hs
    let q := T d hd x hs
    ∃ n, Eval (firstChannel k x f) code (live x.degree (FrameTable.Promotion.output t))
      (live x.degree (t.promote.encodeReply (q.run f))) (q.requests f) n ∧
      n ≤ A*(x.degree+2+d+q.localCost f)^b

structure SecondBlock (k : ℕ) {p : Faithful.Parameters} (U : SecondPlan p) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (j : First p x),
    j.val.Compact → ∀ g : Replies p x,
    (∀ y : Proposal p x, y.val.Good (g y)) → ∀ w : Bits,
    let q := U d hd x j
    ∃ n, Eval (channel k x g) code (held x.degree (FrameTable.Single.word j.val) w)
      (held x.degree (j.val.encodeReply (q.run g)) w) (q.requests g) n ∧
      n ≤ A*(x.degree+2+d+(j.val.degree+2)+q.localCost g+w.length)^b

namespace SecondBlock

variable {U : SecondPlan p} (R : SecondBlock k U)

def factor := 1+4450+R.A
def power := max 15 R.b

theorem expanded (hd : 5 ≤ d) (x : Faithful.Input d) (j : First p x)
    (hc : j.val.Compact) (g : Replies p x)
    (hg : ∀ y : Proposal p x, y.val.Good (g y)) (w : Bits) :
    let q := U d hd x j
    let C := firstChannel k x (Query.induced (U d hd x) g)
    ∃ n, Eval (channel k x g) (.seq (.basic FrameTable.Single.prepare) R.code)
      (C.before j w) (C.after j w) (q.requests g) n ∧
      n ≤ R.factor*(x.degree+2+d+(j.val.degree+2)+q.localCost g+w.length)^R.power := by
  obtain ⟨n,hr,hn⟩ := R.run d hd x j hc g hg w
  have e := Eval.basic (C := channel k x g) (whole_entry x.degree j.val hc w)
    (fun a => held_clean a _ _ _)
  have a := e.seq hr
  rw [List.nil_append] at a
  exact ⟨_,a,sum_bound (by omega) (by omega) le_rfl le_rfl hn⟩

end SecondBlock
end GI.Quartic.Large
