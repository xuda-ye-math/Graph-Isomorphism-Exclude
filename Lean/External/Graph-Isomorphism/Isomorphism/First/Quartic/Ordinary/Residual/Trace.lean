module

public import Isomorphism.First.Alternative.Candidate.Source.Compile
public import Isomorphism.First.Alternative.Promotion.Program

@[expose] public section

/-!
# Calls in a mixed ordinary computation

A local routine sees a tagged request and receives an untagged reply.
The tag distinguishes internal recursive calls from short questions.
The trace expands internal requests in order, preserving repetitions.
The log and time annotations are proof data, invisible to the RAM.
-/

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.FrameTable.Promotion
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Stores Channel Eval)

structure Context (k d : ℕ) where
  base : State
  ports : Ports (8 + k) base
  degree : base.reg 26 = Codec.nat.put d

variable {k d : ℕ}

def slot (w : Bits) : Stores (Context k d) := fun a => a.base.set 0 w

theorem slot_free (w : Bits) (a : Context k d) (i : ℕ) (hi : 34+k ≤ i) :
    (slot w a).reg i = [] := by
  rw [slot, State.set_other _ (show i ≠ 0 by omega)]
  exact a.ports.2 i (by omega)

structure Call where
  child : Bool
  arg : Bits
  reply : Bits
  log : List (Bits × Bits)
  cost : ℕ

def channel (k d : ℕ) : Channel Call (Context k d) where
  saved := 34 + k
  stop := 35 + k
  apart := by omega
  request e := slot (e.child :: e.arg)
  reply e := slot e.reply
  request_clean _ a := slot_free _ a _ (by omega)
  reply_clean _ a := slot_free _ a _ (by omega)

theorem clean (w : Bits) : (channel k d).Good (slot w) :=
  fun a => slot_free _ a _ (by change 34 + k ≤ 35 + k; omega)

inductive Trace (k d : ℕ) (B : Block) : Bits → Bits → List (Bits × Bits) → ℕ → Prop where
  | node {x y : Bits} {l : List Call} {n m : ℕ}
      (run : Eval (channel k d) B (slot x) (slot y) l n)
      (child : ∀ e ∈ l, e.child = true → Trace k d B e.arg e.reply e.log e.cost)
      (outside : ∀ e ∈ l, e.child = false → e.log = [(e.arg,e.reply)] ∧ e.cost = 0)
      (price : n + (l.map Call.cost).sum ≤ m) :
      Trace k d B x y (l.flatMap Call.log) m

def tape (pre : List (Bits × Bits)) := pre.flatMap fun z => Driver.frame z.2

def event (y : Bits) : List (Bits × Bits) → Bits
  | [] => false :: y
  | z :: _ => true :: z.1

end GI.Quartic.OrdinaryRAM
