module

public import GIReduce.Bound.Quartic.Driver.Stage
public import Isomorphism.First.Alternative.Candidate.Prefix

@[expose] public section

/-!
# Structural dialogues for the quartic candidate bound

Each request retains its parent degree and an arbitrary continuation
word. A dialogue records the actual order and multiplicity of the
proposals. Neither thresholds nor recursive execution belong to the
structural program.
-/

namespace GI.Quartic.Large

open GI.RAM GI.RAM.Driver
open GI.Graph.FirstPlans.Alternative.Direct (registers)
open GI.Graph.FirstPlans.Alternative.Candidate (Emits pending saved)

variable {d : ℕ}

inductive Dialogue (k : ℕ) (B : Code) {p : Faithful.Parameters} (x : Faithful.Input d)
    (g : Replies p x) : Plan p x → Entry → ℕ → Prop where
  | done {e : Entry} {a : x.Reply} {n : ℕ}
      (emit : Emits k d B e (fun s tail => registers.returned s (x.encodeReply a) tail) n) :
      Dialogue k B x g (.done a) e (e.ticks+n)
  | charge {e : Entry} {q n} (w : ℕ) (next : Dialogue k B x g q e n) :
      Dialogue k B x g (.charge w q) e n
  | ask {e : Entry} {y : Proposal p x} {cont : y.val.Reply → Plan p x}
      {rest : Bits} {n m : ℕ}
      (emit : Emits k d B e (fun s tail =>
        pending k s tail y.val.payload.encode (saved x.degree rest)) n)
      (next : Dialogue k B x g (cont (g y))
        (.resume (y.val.encodeReply (g y)) (saved x.degree rest)) m) :
      Dialogue k B x g (.ask y cont) e (e.ticks+n+m)

/-- A single entry and resume pair for the structural part of every
large node. The time bound excludes the processing of proposals. -/
structure Dialogues (k : ℕ) {p : Faithful.Parameters}
    (S : ∀ d, 5 ≤ d → Expansion p d) where
  body : Code
  A : ℕ
  b : ℕ
  intervals : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d)
      (hs : 1 < x.degree) (hp : requestScale d < x.degree + 2) (g : Replies p x),
    (∀ y : Proposal p x, y.val.Good (g y)) →
    let q := (S d hd).expand x hs hp
    ∃ n, Dialogue k body x g q (.start x.payload.encode) n ∧
      n ≤ A * (x.degree + 2 + d + q.localCost g)^b

end GI.Quartic.Large
