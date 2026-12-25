module

public import Isomorphism.First.Quartic.First.Replay.Ports

@[expose] public section

/-!
# A local replay program for exact frames

The input is the original frame preceded by the actual replies so far,
newest first. An initial false bit marks the frame. Each reply has a
true bit and a length field. The program emits either a complete short
question or the final encoded answer. Local charges have no visible
output and do not create additional turns.
-/

noncomputable section

namespace GI.Quartic.Large

open GI.RAM GI.Faithful
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Context)
open GI.Graph.FirstPlans.Alternative.Promoted (held held_write held_ports)

namespace Replay

variable {d : ℕ} {j : Internal d} {F : Ordinary.Frame j} {c : Ordinary.Rules}

abbrev Task (F : Ordinary.Frame j) (c : Ordinary.Rules) :=
  Query (fun z : F.Request c => z.val.Reply) j.Reply

def start (F : Ordinary.Frame j) := false :: shortWord F

def event : Task F c → Bits
  | .done a => false :: j.encodeReply a
  | .ask z _ => true :: ShortRead.Second.question j.measure z.val
  | .charge _ q => event q

inductive Reached (f : ∀ z : F.Request c, z.val.Reply) (root : Task F c) :
    Bits → Task F c → Prop where
  | initial : Reached f root (start F) root
  | charged {v q i} : Reached f root v (.charge i q) → Reached f root v q
  | answered {v z next} : Reached f root v (.ask z next) →
      Reached f root (record (z.val.wireReply (f z)) v) (next (f z))

end Replay

open Replay

/-- The local program has access to the current degree and its input
word. It restores all other registers and the caller's memory. A price
is required only on actual prefixes under correct compressed replies. -/
structure Replay (k : ℕ) {c : Ordinary.Rules} (S : Solvers c) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Ordinary.Frame j) (he : F.Exact),
    j.Compact → ∀ (f : ∀ z : F.Request c, z.val.Reply),
    (∀ z : F.Request c, z.val.Good (f z)) →
    let root := (S d hd).expand j F he
    ∀ v q, Reached f root v q → ∀ s : State, FrameTable.Promotion.Ports (6+k) s →
    s.reg 26 = Codec.nat.put d →
    RunsTo code (s.set 0 v) (s.set 0 (event q)) (A*(2+d+root.localCost f+v.length)^b)

namespace Replay

variable {c : Ordinary.Rules} {S : Solvers c} {d k : ℕ} {j : Internal d}
    {F : Ordinary.Frame j} (R : Replay k S) (hd : 5 ≤ d) (he : F.Exact) (hc : j.Compact)
    (f : ∀ z : F.Request c, z.val.Reply) (hf : ∀ z : F.Request c, z.val.Good (f z))

def turn (k : ℕ) (P : Program) := Program.seq (archive (buffer k).saved) P

include hc hf in
theorem turn_run (n : ℕ) (w v : Bits) (q : Task F c)
    (h : Reached f ((S d hd).expand j F he) v q) :
    Batch (turn k R.code) (held (k := k) (d := d) n v w)
      (held n (event q) (record v w))
      (1+(30*v.length+13)+R.A*(2+d+((S d hd).expand j F he).localCost f+v.length)^R.b) := by
  apply (archive_run n v w).seq
  intro a
  have u := R.run d hd j F he hc f hf v q h (held n [] (record v w) a)
    (held_ports a n _) (degree n _ a)
  rw [held_write,held_write] at u
  exact u

end Replay
end GI.Quartic.Large
