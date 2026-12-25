module

public import Isomorphism.First.Quartic.Ordinary.Residual.Trace
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Branch

@[expose] public section

/-!
# A single mixed job on the physical request register

A job may issue an external question or suspend for a smaller job.
The list records both sorts of request. Its child subsequence is the
one used for counting nodes, and expanding the child subsequence
recovers exactly the external dialogue of the mathematical program.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Tasks
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Channel Eval)

universe u v

structure Wire (B : Branch.{u,v,0}) {Q : Type} (R : Q → Type) where
  input : B.Node → Bits
  output : ∀ x, B.Reply x → Bits
  question : Q → Bits
  answer : ∀ z, R z → Bits

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}

namespace Wire

variable (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (x : B.Node)

abbrev Label (B : Branch.{u,v,0}) (Q : Type) (x : B.Node) := B.Child x ⊕ Q

def ask : Label B Q x → Bits
  | .inl y => true :: W.input (B.next x y)
  | .inr z => false :: W.question z

def reply : Label B Q x → Bits
  | .inl y => W.output (B.next x y) ((P.recall x y).run f)
  | .inr z => W.answer z (f z)

def requests : Label B Q x → List Q
  | .inl y => (P.recall x y).requests f
  | .inr z => [z]

def channel (k d : ℕ) : Channel (Label B Q x) (Context k d) where
  saved := 34 + k
  stop := 35 + k
  apart := by omega
  request e := slot (W.ask x e)
  reply e := slot (W.reply P f x e)
  request_clean _ a := slot_free _ a _ (by omega)
  reply_clean _ a := slot_free _ a _ (by omega)

def result := W.output x ((P.execute x).run f)

def Local (k d : ℕ) (code : Block) (input : Bits) (fee : ℕ) : Prop :=
  ∃ (l : List (Label B Q x)) (n : ℕ),
    Eval (W.channel P f x k d) code (slot input) (slot (W.result P f x)) l n ∧
    n ≤ fee ∧ l.filterMap Sum.getLeft? = P.trace x f ∧
    l.flatMap (requests P f x) = (P.execute x).requests f

theorem clean (k d : ℕ) (w : Bits) : (W.channel P f x k d).Good (slot w) :=
  fun a => slot_free _ a _ (by change 34 + k ≤ 35 + k; omega)

end Wire

end GI.Quartic.OrdinaryRAM
