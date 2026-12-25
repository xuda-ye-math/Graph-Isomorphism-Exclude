module

public import Isomorphism.First.Alternative.Ordinary.Charges
public import Isomorphism.First.Alternative.Promoted.Source

@[expose] public section

/-!
# Register layout across an internal presentation

The same stop and saved-data registers are used on both sides of
substitution. A witness context is only used to bound the length of
the saved word. The executions themselves hold for every context.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.RAM GI.Faithful Candidate Candidate.Source

variable {k d : ℕ}

def witness (k d : ℕ) : Context k d where
  base := (State.initial []).set 26 (Codec.nat.put d)
  ready := by
    refine ⟨⟨rfl,?_⟩,rfl⟩
    intro i hi
    rw [State.set_other _ (show i ≠ 26 by omega)]
    simp [State.initial]
  tail := []

theorem live_spare (a : Context k d) (n : ℕ) (v : Bits) :
    (live n v a).reg (buffer k).saved = [] := by
  rw [live,State.set_other _ (show (buffer k).saved ≠ parent k by
    change 29+k ≠ 31+k; omega)]
  exact plain_free a v _ le_rfl

def held (n : ℕ) (v w : Bits) : Stores (Context k d) :=
  fun a => (live n v a).set (buffer k).saved w

theorem held_clean (a : Context k d) (n : ℕ) (v w : Bits) :
    (held n v w a).reg (buffer k).temp = [] := by
  rw [held,State.set_other _ (buffer k).saved_temp.symm]
  exact live_clean a n v

theorem held_write (a : Context k d) (n : ℕ) (v w : Bits) :
    (held n [] w a).set 0 v = held n v w a := by
  rw [held,State.swap_set _ (show (buffer k).saved ≠ 0 by change 29+k ≠ 0; omega),
    live_write]
  rfl

theorem held_ports (a : Context k d) (n : ℕ) (w : Bits) :
    FrameTable.Promotion.Ports (6+k) (held n [] w a) := by
  obtain ⟨l,r⟩ := live_ports a n
  constructor
  · intro i hi
    rw [held,State.set_other _ (show i ≠ (buffer k).saved by change i ≠ 29+k; omega)]
    exact l i hi
  · intro i hi
    rw [held,State.set_other _ (show i ≠ (buffer k).saved by change i ≠ 29+k; omega)]
    exact r i hi

def firstChannel (k : ℕ) (B : Family) (x : Faithful.Input d) (f : B.Responses x) :
    Channel (B.strategy.params.First x) (Context k d) where
  saved := (buffer k).saved
  stop := (buffer k).temp
  apart := (buffer k).saved_temp
  request j := live x.degree j.val.payload.encode
  reply j := live x.degree (j.val.encodeReply (f j))
  request_clean _ a := live_clean a _ _
  reply_clean _ a := live_clean a _ _

end GI.Graph.FirstPlans.Alternative.Promoted
